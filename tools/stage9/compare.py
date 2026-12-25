#!/usr/bin/env python3
"""Stage 9: compile and run matched clients; do not run unsafe negative cases."""
import argparse
import os
from pathlib import Path
import re
import resource
import shutil
import signal
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns

sys.dont_write_bytecode = True
from edits import CHANGES, Change

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TARGET = ROOT / "target"
NERA = TARGET / "debug/nera"
LANGS = ("c", "rs", "nera")


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def command(cwd, args, status=0, message=""):
    start = perf_counter_ns()
    result = subprocess.run(args, cwd=cwd, text=True, capture_output=True, timeout=120,
                            env={**os.environ, "LC_ALL": "C", "TMPDIR": str(cwd)})
    ms = (perf_counter_ns() - start) / 1e6
    output = result.stdout + result.stderr
    require(result.returncode == status and message in output,
            f"{args}: expected {status} {message}, got {result.returncode}\n{output[:3000]}")
    return ms, output


def prepare(case, work, edit=None):
    client = "rehome" if case == "relocate" else "app"
    folder = "intrusive" if case == "relocate" else case
    for path in (HERE / case).iterdir():
        if path.suffix in (".h", ".rs", ".c"):
            shutil.copyfile(path, work / path.name)
    for role, module in [("core", case), ("app", client)]:
        original = ROOT / "spec/cases/modules" / folder / (module + ".nera")
        shutil.copyfile(original, work / (role + ".nera"))
    if edit:
        for lang, (old, new) in zip(LANGS, [edit.c, edit.rust, edit.nera], strict=True):
            file = work / f"{edit.file}.{lang}"
            text = file.read_text()
            require(old != new and text.count(old) == 1, f"{case}/{edit.name}: {file} drifted: {old}")
            file.write_text(text.replace(old, new))
    return ["--module", case + "=core.nera", "--module", client + "=app.nera",
            "--entry", client + "::main"]


def commands(modules):
    return {
        "c": ["gcc", "-std=c17", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O0",
              "core.c", "app.c", "-o", "c"],
        "rs": ["rustc", "--edition=2024", "-D", "warnings", "-C", "opt-level=0", "app.rs", "-o", "rs"],
        "nera": [NERA, "build", "--emit", "exe", *modules, "-o", "nera"],
        "verify": [NERA, "verify", *modules],
    }


def positive(work, modules, expected):
    times = {}
    for lang, args in commands(modules).items():
        (work / lang).unlink(missing_ok=True)
        times[lang], out = command(work, args)
        if lang == "verify":
            require("verification preview (experimental): Checked" in out and
                    "explicit trust entries: 0" in out, out[:1200])
    for lang in LANGS:
        command(work, ["./" + lang], expected)
    _, out = command(work, [NERA, "run", *modules])
    require(f"return: {expected}" in out.splitlines(), out)
    return times


def negative(work, modules, case, edit: Change):
    cmds = commands(modules)
    fn, pos, reason = edit.diagnostic
    _, out = command(work, cmds["verify"], 1, "verification preview (experimental): Unproved")
    pattern = (re.escape(reason) + r"[^\n]*\n  in function `" + re.escape(fn) + r"`\n  --> "
               + re.escape(f"{edit.file}.nera:{pos} (bytes "))
    require(re.search(pattern, out), f"{case}/{edit.name}: missing {fn} {pos} {reason}\n{out[:2600]}")
    if edit.outcome == "assert":
        # Only deliberately false comparisons of live objects are executed.
        # The list's forward chain is intact, including during Rust unwinding.
        command(work, cmds["c"])
        command(work, cmds["rs"])
        _, c = command(work, ["./c"], -signal.SIGABRT, "Assertion")
        _, rs = command(work, ["./rs"], 101, "assertion `left == right` failed")
        checks = {
            "pool": ("p->generation[t.slot] == t.generation", "self.generation[t.slot], t.generation"),
            "relocate": ("x->prev == left && right->prev == x", "right.as_ref().prev, Some(x)"),
            "graph": ("a->arc == b && a->jump == b", "(a.arc, a.jump), (y, y)"),
        }
        c_check, rs_check = checks[case]
        require(c_check in c and "core.c:" in c, c)
        site = f"assert_eq!({rs_check});"
        lines = (work / "core.rs").read_text().splitlines()
        matches = [i for i, line in enumerate(lines, 1) if site in line]
        require(len(matches) == 1 and f"core.rs:{matches[0]}:" in rs, rs)
        return "C=runtime-assert Rust=runtime-assert"
    # Compile only: a successful C build is NOT permission to execute it.
    _, rs = command(work, cmds["rs"], 1, f"error[{edit.outcome}]")
    require(f"--> {edit.file}.rs:" in rs, rs)
    if case == "graph":
        # Direct duplicate free, visible to GCC without looking through a wrapper.
        command(work, cmds["c"], 1, "-Werror=use-after-free")
        c = "diagnostic(-Werror)"
    else:
        command(work, cmds["c"])
        c = "accepted-not-run"
    return f"C={c} Rust={edit.outcome}"


def inventory(work, case):
    # Fixed, rustfmt-formatted fixtures with // comments and no brace literals.
    # Count whole, non-comment lines touching an unsafe block, not just keywords.
    def lines(file):
        return [s for line in (work / file).read_text().splitlines()
                if (s := line.partition("//")[0].strip())]
    core = lines("core.rs")
    blocks = depth = area = 0
    for line in core:
        if re.search(r"\bunsafe\s*\{", line):
            require(depth == 0, "nested unsafe requires inventory review")
            blocks += 1
        elif not depth:
            continue
        area += 1
        depth += line.count("{") - line.count("}")
        require(depth >= 0, "unsafe extent")
    require(depth == 0 and (blocks != 0) == (case == "relocate"), "unsafe profile changed")
    require(not any(re.search(r"\bunsafe\b", s) for s in lines("app.rs")), "unsafe client")
    app = lines("app.nera")
    # The production files also contain other entry points. Count the
    # main-client prefix separately; never remove functions from the build.
    extra = {"bump": "fn cancel()", "pool": "fn lifo()"}
    prefix = (next(i for i, line in enumerate(app) if line.startswith(extra[case]))
              if case in extra else len(app))
    print(f"{case} lines C(header/core/app)={len(lines('api.h'))}/{len(lines('core.c'))}/{len(lines('app.c'))} "
          f"Rust(core/app)={len(core)}/{len(lines('app.rs'))} unsafe(blocks/lines)={blocks}/{area} "
          f"Nera(core/app/main-prefix)={len(lines('core.nera'))}/{len(app)}/{prefix}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=1, help="serial cold-output builds per baseline")
    args = parser.parse_args()
    require(args.samples > 0 and NERA.is_file(), "use positive samples and cargo build --bin nera first")
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    for tool in ["gcc", "rustc", NERA]:
        print(command(TARGET, [tool, "--version"])[1].splitlines()[0])
    require(set(CHANGES) == {"bump", "pool", "relocate", "graph"}, "case inventory changed")
    for case, edits in CHANGES.items():
        require(len(edits) == len({e.name for e in edits}) == 3, f"{case}: edit inventory changed")
        with tempfile.TemporaryDirectory(dir=TARGET) as tmp:
            work = Path(tmp)
            modules = prepare(case, work)
            inventory(work, case)
            expected = 49 if case == "bump" else 42
            samples = [positive(work, modules, expected) for _ in range(args.samples)]
            print(case, f"base={expected}", f"n={args.samples}", "ms",
                  *(f"{key}={median(row[key] for row in samples):.3f}" for key in samples[0]))
        for edit in edits:
            with tempfile.TemporaryDirectory(dir=TARGET) as tmp:
                work = Path(tmp)
                modules = prepare(case, work, edit)
                if isinstance(edit.outcome, int):
                    positive(work, modules, edit.outcome)
                    print(case, edit.name, "all accepted, return", edit.outcome)
                else:
                    result = negative(work, modules, case, edit)
                    print(case, edit.name, result, "Nera=Unproved", *edit.diagnostic)
    print("4 baselines and 12 paired edits passed")


if __name__ == "__main__":
    main()

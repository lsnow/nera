//! Independent straight-line programs. Only the predicate header is shared
//! with the nonempty-middle example. No verifier shapes or tables as input.
pub const MAIN: &str = include_str!("tree-repair.nera");
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Edit {
    Single,
    Double,
    Staged,
    Level,
    Over,
    Swapped,
}
use Edit::*;

/// Grow the left or right side of B in X(A,Y(B,C)). The inserted
/// node must be reparented to X or Y, not left hanging from the new root.
pub fn inner(left: bool, mirror: bool) -> String {
    let (setup, _) = MAIN.split_once("    // Insert").unwrap();
    let (key, side, owner, x, y) = if left {
        (25, "left", "px", "pz", "nil")
    } else {
        (35, "right", "py", "nil", "pz")
    };
    let setup = setup.replace("z.key=60", &format!("z.key={key}"));
    let src = format!(
        "{setup}
    unfold Tree(first,nil,nil); unfold Tree(y,nil,px);
    unfold Tree(b,nil,py); unfold Tree(z,nil,nil);
    assert b.{side}==nil; b.{side}=pz; z.parent=pb;
    b.height=z.height+1; y.height=b.height+1; first.height=y.height+1;
    fold Tree(z,nil,pb); fold Tree(b,nil,py);
    fold Tree(y,nil,px); fold Tree(first,nil,nil);
    let heavy=first;
    unfold Tree(heavy,nil,nil); unfold Tree(y,nil,px);
    unfold Tree(b,nil,py); unfold Tree(z,nil,pb);
    heavy.right={x}; y.left={y}; z.parent={owner};
    heavy.parent=pb; y.parent=pb; b.parent=nil; b.left=px; b.right=py;
    heavy.height=2; y.height=2; b.height=y.height+1;
    fold Tree(z,nil,{owner}); fold Tree(heavy,nil,pb); fold Tree(y,nil,pb);
    fold Tree(b,nil,nil); let balanced=b;
    unfold Tree(balanced,nil,nil); unfold Tree(heavy,nil,pb); unfold Tree(y,nil,pb);
    unfold Tree(a,nil,px); unfold Tree(c,nil,py); unfold Tree(z,nil,{owner});
    assert z.parent=={owner}; assert heavy.right=={x}; assert y.left=={y};
    let answer=y.key;
    free(a); free(c); free(z); free(heavy); free(y); free(balanced);
    return answer; }}"
    );
    if !mirror {
        return src;
    }
    // Reverse the declared traversal order and reflect the keys around 42.
    let mut reverse = src.replace(
        "Tree(l,end,root); Tree(r,end,root);",
        "Tree(r,end,root); Tree(l,end,root);",
    );
    for (node, old) in [("x", 20), ("a", 10), ("b", 30), ("c", 50), ("z", key)] {
        reverse = reverse.replace(
            &format!("{node}.key={old};"),
            &format!("{node}.key={};", 84 - old),
        );
    }
    reverse
}

/// Start from X(-,Y), optionally below U(□,W). All five keys deliberately
/// coincide. The two negative controls still use every original allocation.
pub fn small(edit: Edit, below: bool, mirror: bool) -> String {
    assert!(!below || matches!(edit, Single | Double));
    let (header, _) = MAIN.split_once("fn main").unwrap();
    let mut code = String::from("fn main()->u64 { let nil=null<Node>();\n");
    for n in if below { "xyzuw" } else { "xyz" }.chars() {
        code += &format!("let {n}=alloc<Node>(1); let p{n}=&raw mut *{n}; {n}.key=42;\n");
    }
    let parent = if below { "pu" } else { "nil" };
    code += &format!("x.parent={parent}; x.left=nil; x.right=py; x.height=2;\n");
    code += "y.parent=px; y.left=nil; y.right=nil; y.height=1;
        z.parent=nil; z.left=nil; z.right=nil; z.height=1;
        fold Tree(z,nil,nil); fold Tree(y,nil,px);\n";
    code += &format!("fold Tree(x,nil,{parent});\n");
    if below {
        code += "u.parent=nil; u.left=px; u.right=pw; u.height=3;
            w.parent=pu; w.left=nil; w.right=nil; w.height=1;
            fold Tree(w,nil,pu); fold Tree(u,nil,nil);
            let first=u; unfold Tree(first,nil,nil); unfold Tree(x,nil,pu);\n";
    } else {
        code += "let first=x; unfold Tree(first,nil,nil);\n";
    }
    let x = if below { "x" } else { "first" };
    if matches!(edit, Level | Over) {
        code +=
            &format!("unfold Tree(z,nil,nil); {x}.left=pz; z.parent=px; fold Tree(z,nil,px);\n");
    } else {
        let field = if matches!(edit, Double | Staged) {
            "left"
        } else {
            "right"
        };
        code += &format!(
            "unfold Tree(y,nil,px); unfold Tree(z,nil,nil);
            assert y.{field}==nil; y.{field}=pz; z.parent=py;
            y.height=z.height+1; {x}.height=y.height+1;
            fold Tree(z,nil,py); fold Tree(y,nil,px);\n"
        );
        if below {
            code += "first.height=x.height+1;\n";
        }
    }
    code += &format!("fold Tree({x},nil,{parent});\n");
    if below {
        code += "fold Tree(first,nil,nil);\n";
    }
    code += "let heavy=first; unfold Tree(heavy,nil,nil);\n";
    if below {
        code += "unfold Tree(x,nil,pu);\n";
    }
    let x = if below {
        "x"
    } else if edit == Staged {
        "partial"
    } else {
        "heavy"
    };
    if edit == Staged {
        code += "unfold Tree(y,nil,px); unfold Tree(z,nil,py);
            y.left=nil; heavy.right=pz; y.parent=pz; z.parent=px; z.right=py;
            y.height=1; z.height=y.height+1;
            fold Tree(y,nil,pz); fold Tree(z,nil,px); fold Tree(heavy,nil,nil);
            let partial=heavy;
            unfold Tree(partial,nil,nil); unfold Tree(z,nil,px);
            partial.right=nil; partial.parent=pz; z.parent=nil; z.left=px; partial.height=1;
            fold Tree(partial,nil,pz); fold Tree(z,nil,nil);
            let done=z; unfold Tree(done,nil,nil);
            assert done.left==px; assert done.right==py; let answer=done.key;
            unfold Tree(partial,nil,pz); unfold Tree(y,nil,pz);\n";
    } else if edit == Level {
        code += "unfold Tree(y,nil,px); unfold Tree(z,nil,px); let answer=y.key;\n";
    } else {
        code += "unfold Tree(y,nil,px);\n";
        let double = matches!(edit, Double | Swapped);
        let (top, pivot) = if double { ("z", "pz") } else { ("y", "py") };
        if double {
            // Fused two-axis replacement: the final pivot was a grandchild.
            code += "unfold Tree(z,nil,py);\n";
            code += if edit == Double {
                "y.left=nil;\n"
            } else {
                "y.right=nil;\n"
            };
            code += &format!(
                "{x}.right=nil; {x}.parent=pz; y.parent=pz;
                z.parent={parent}; z.left=px; z.right=py;
                {x}.height=1; y.height=1; z.height=y.height+1;
                fold Tree({x},nil,pz); fold Tree(y,nil,pz);\n"
            );
        } else {
            code += &format!("{x}.right=nil; {x}.parent=py; y.left=px; y.parent={parent};\n");
            if edit == Over {
                code += &format!("y.height={x}.height+1;\n");
            } else {
                code += &format!("{x}.height=1;\n");
            }
            code += &format!("fold Tree({x},nil,py);\n");
        }
        code += &format!("fold Tree({top},nil,{parent});\n");
        let root = if below {
            code += &format!(
                "heavy.left={pivot}; heavy.height=3; fold Tree(heavy,nil,nil);
                let done=heavy; unfold Tree(done,nil,nil); assert done.left=={pivot};
                unfold Tree({top},nil,pu);\n"
            );
            top
        } else {
            code += &format!("let done={top}; unfold Tree(done,nil,nil);\n");
            "done"
        };
        code += &format!(
            "assert {root}.left==px; let answer={root}.key; unfold Tree({x},nil,{pivot});\n"
        );
        code += match edit {
            Over => "unfold Tree(z,nil,px);\n",
            Single => "unfold Tree(z,nil,py);\n",
            _ => "unfold Tree(y,nil,pz);\n",
        };
    }
    code += &format!("free({x});\n");
    let y = if !below && matches!(edit, Single | Over) {
        "done"
    } else {
        "y"
    };
    let z = if !below && matches!(edit, Double | Staged | Swapped) {
        "done"
    } else {
        "z"
    };
    code += &format!("free({y}); free({z});\n");
    if below {
        code += "unfold Tree(w,nil,pu); free(w); free(done);\n";
    }
    code += "return answer; }\n";
    if mirror {
        code = code
            .replace("left", "TEMP")
            .replace("right", "left")
            .replace("TEMP", "right");
    }
    format!("{header}{code}")
}

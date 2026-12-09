//! Pure address observations, separate from resource identities and permissions.
//! The surrounding typed IR checks pointee types. Location equality never
//! implies liveness, initialization, disjointness, or dereference authority.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AddressValue<I> {
    Null,
    Location { allocation: I, offset: u64 },
    Unknown,
}
impl<I: Copy + Eq> AddressValue<I> {
    /// Different allocation names alone do not prove different machine addresses.
    /// Unknown is not a logical variable: Unknown == Unknown remains unknown.
    pub fn equality(self, other: Self) -> Option<bool> {
        match (self, other) {
            (Self::Null, Self::Null) => Some(true),
            (
                Self::Location {
                    allocation: a,
                    offset: x,
                },
                Self::Location {
                    allocation: b,
                    offset: y,
                },
            ) if a == b => Some(x == y),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::AddressValue::*;
    #[test]
    fn equality_is_about_observed_addresses_not_permissions_or_variable_identity() {
        let a = Location {
            allocation: 1u32,
            offset: 8,
        };
        let b = Location {
            allocation: 2u32,
            offset: 8,
        };
        assert_eq!(Null::<u32>.equality(Null), Some(true));
        assert_eq!(a.equality(a), Some(true));
        assert_eq!(
            a.equality(Location {
                allocation: 1,
                offset: 0
            }),
            Some(false)
        );
        for (a, b) in [(a, b), (a, Null), (Unknown, Null), (Unknown, Unknown)] {
            assert_eq!(a.equality(b), None);
            assert_eq!(b.equality(a), None);
        }
    }
}

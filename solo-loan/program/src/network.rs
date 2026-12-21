//! Immutable network identities. Default builds remain local fixtures.
use super::K;
#[cfg(not(feature = "devnet"))]
pub const MINT: K = K::new_from_array([11; 32]);
#[cfg(not(feature = "devnet"))]
pub const REV: K = K::new_from_array([12; 32]);
#[cfg(not(feature = "devnet"))]
pub const REC: K = K::new_from_array([13; 32]);
#[cfg(feature = "devnet")]
pub const MINT: K = K::from_str_const("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
#[cfg(feature = "devnet")]
pub const REV: K = K::from_str_const("BDk5QyqqhvhJXiKT1TLso6GcbR2GkAvs3QrAqdwquBE8");
#[cfg(feature = "devnet")]
pub const REC: K = K::from_str_const("8mW43yiChJHuK8EUvMpxDiayR8FhGdnGWKFV3DZMpyVA");

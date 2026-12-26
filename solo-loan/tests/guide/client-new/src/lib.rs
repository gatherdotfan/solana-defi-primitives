#![allow(dead_code)]
include!(concat!(env!("GUIDE_DIR"), "/block-01.rs"));
include!(concat!(env!("GUIDE_DIR"), "/block-02.rs"));
include!(concat!(env!("GUIDE_DIR"), "/block-03.rs"));
include!(concat!(env!("GUIDE_DIR"), "/block-04.rs"));
include!(concat!(env!("GUIDE_DIR"), "/block-05.rs"));
include!(concat!(env!("GUIDE_DIR"), "/block-06.rs"));
include!(concat!(env!("GUIDE_DIR"), "/block-07.rs"));
include!(concat!(env!("GUIDE_DIR"), "/block-08.rs"));
struct Entry {
    principal_booked: bool,
    end_booked: [bool; 2],
    free: [u64; 2],
}
impl Entry {
    fn add(&mut self, coin: u8, amount: u64) {
        self.free[coin as usize] += amount
    }
}
include!(concat!(env!("GUIDE_DIR"), "/block-10.rs"));

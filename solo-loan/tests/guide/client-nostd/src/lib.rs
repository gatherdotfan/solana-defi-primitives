#![no_std]
#![allow(dead_code)]
const LOAN_PROGRAM: pinocchio::Address = pinocchio::Address::new_from_array(*b"0123456789abcdefghijklmnopqrstuv");
include!(concat!(env!("GUIDE_DIR"), "/block-09.rs"));

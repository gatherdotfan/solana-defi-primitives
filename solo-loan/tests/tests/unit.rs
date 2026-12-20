use solo_loan::*;
#[test]
fn decoding() {
    for (tag, len) in [85, 1, 1, 85, 2, 1, 2, 1, 2, 1].into_iter().enumerate() {
        let mut d = vec![0; len];
        d[0] = tag as u8;
        if tag == 8 {
            d[1] = 1
        }
        assert_eq!(decode(&d).unwrap(), tag as u8);
        for i in 0..len {
            assert!(decode(&d[..i]).is_err())
        }
        d.push(0);
        assert!(decode(&d).is_err());
    }
    for d in [&[4, 2][..], &[6, 3], &[8, 0], &[8, 3], &[10]] {
        assert!(decode(d).is_err())
    }
    for i in [9, 10, 83, 84] {
        let mut d = [0; 85];
        d[i] = 2;
        assert!(decode(&d).is_err())
    }
}
#[test]
fn rounding() {
    for p in 1..=10001 {
        let f = fee(p).unwrap();
        assert!((f - 1) * 100 < p && f * 100 >= p)
    }
    assert!(fee(0).is_err() && fee(u64::MAX).is_err());
    assert!(maturity(i64::MAX, 1).is_err() && maturity(0, 0).is_err());
    assert_eq!(maturity(i64::MAX - 1, 1).unwrap(), i64::MAX)
}
#[test]
fn wire_offsets() {
    use solana_address::Address;
    use solo_loan_tests::*;
    let k = Address::new_from_array([44; 32]);
    let d = Deal {
        b: k,
        n: k,
        f: k,
        id: 0x0102,
        pt: true,
        ct: false,
        deadline: -8,
        duration: 1,
        allowed: k,
    };
    for op in [0, 3] {
        let bytes = d.call(op, 0, k).data;
        assert_eq!(decode(&bytes).unwrap(), op);
        assert_eq!(&bytes[1..11], &[2, 1, 0, 0, 0, 0, 0, 0, 1, 0]);
        for (j, v) in [P, C, R, (-8i64) as u64, 1].into_iter().enumerate() {
            assert_eq!(&bytes[11 + j * 8..19 + j * 8], &v.to_le_bytes())
        }
        assert_eq!(&bytes[51..83], k.as_ref());
        assert_eq!(bytes[83..], [0, 0])
    }
}

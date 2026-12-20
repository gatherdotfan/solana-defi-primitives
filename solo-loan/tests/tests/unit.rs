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

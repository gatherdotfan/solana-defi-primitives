use solo_vault::*;
#[test]
fn exact_decoder() {
    for op in 0..=255 {
        for len in 0..24 {
            let mut d = vec![0; len];
            if len > 0 {
                d[0] = op;
            }
            assert_eq!(
                decode(&d).is_ok(),
                (op == 0 && len == 10) || (op == 1 && len == 9)
            );
        }
    }
    let mut d = vec![0; 10];
    d[9] = 2;
    assert_eq!(decode(&d), Err(Error::InvalidInstruction));
    d[9] = 1;
    d[1..9].copy_from_slice(&u64::MAX.to_le_bytes());
    assert_eq!(
        decode(&d),
        Ok(Instruction::Create {
            id: u64::MAX,
            backup: true
        })
    );
}
#[test]
fn state_layout() {
    for backup in [None, Some([3; 32])] {
        let s = State {
            recipient: [1; 32],
            authority: [2; 32],
            backup,
            id: u64::MAX,
            bump: 254,
        };
        let d = s.encode();
        assert_eq!(State::decode(&d), Ok(s));
        for len in 0..LEN {
            assert!(State::decode(&d[..len]).is_err());
        }
        let mut extra = d.to_vec();
        extra.push(0);
        assert!(State::decode(&extra).is_err());
        for offset in [0, 8, 9] {
            let mut bad = d;
            bad[offset] = 255;
            assert!(State::decode(&bad).is_err());
        }
    }
    let mut d = State {
        recipient: [1; 32],
        authority: [2; 32],
        backup: None,
        id: 0,
        bump: 0,
    }
    .encode();
    d[74] = 1;
    assert!(State::decode(&d).is_err());
    d[74] = 0;
    d[42..74].fill(1);
    assert!(State::decode(&d).is_err());
}
#[test]
fn arithmetic_boundaries() {
    assert_eq!(balances(11, 2, 1, 10), Ok((10, 3)));
    assert_eq!(balances(11, 2, 0, 10), Err(Error::ZeroAmount));
    assert_eq!(balances(11, 2, 12, 10), Err(Error::InsufficientFunds));
    assert_eq!(balances(11, 2, 2, 10), Err(Error::Reserve));
    assert_eq!(balances(1, 2, 1, 0), Err(Error::Reserve));
    assert_eq!(balances(11, u64::MAX, 1, 10), Err(Error::Overflow));
    assert_eq!(
        balances(u64::MAX, 0, u64::MAX - 1, 0),
        Ok((1, u64::MAX - 1))
    );
}
#[test]
fn pda_seeds() {
    let program = solana_address::Address::new_from_array([7; 32]);
    let recipient = [8; 32];
    for id in [0, 1, 256, u64::MAX] {
        let got = pda(&program, &recipient, id).unwrap();
        assert_eq!(
            got,
            solana_address::Address::find_program_address(
                &[b"solo-vault", &recipient, &id.to_le_bytes()],
                &program
            )
        );
    }
    assert_ne!(pda(&program, &recipient, 0), pda(&program, &recipient, 1));
}

proptest::proptest! {
    #[test]
    fn arbitrary_payloads_never_panic(bytes in proptest::collection::vec(proptest::prelude::any::<u8>(),0..256)) {
        let _=decode(&bytes);let _=State::decode(&bytes);
    }
    #[test]
    fn successful_arithmetic_conserves(v in proptest::prelude::any::<u64>(),r in proptest::prelude::any::<u64>(),a in proptest::prelude::any::<u64>(),reserve in proptest::prelude::any::<u64>()) {
        if let Ok((after,received))=balances(v,r,a,reserve) {
            proptest::prop_assert!(a>0 && after>=reserve && after>0 && after<v && received>r);
            proptest::prop_assert_eq!(v as u128+r as u128,after as u128+received as u128);
        }
    }
}

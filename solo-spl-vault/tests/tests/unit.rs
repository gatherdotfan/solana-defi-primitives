use solo_spl_vault::*;
#[test]
fn layout_and_rejections() {
    let s = State {
        mint: [1; 32],
        decimals: 6,
        recipient: [2; 32],
        recipient_owner: [6; 32],
        token: [3; 32],
        authority: [4; 32],
        backup: None,
        id: u64::MAX,
        bump: 255,
    };
    let d = s.encode();
    assert_eq!(d.len(), 212);
    assert_eq!(State::decode(&d), Ok(s.clone()));
    for index in [0, 8, 9, 139] {
        let mut bad = d;
        bad[index] = 3;
        assert_eq!(State::decode(&bad), Err(Error::InvalidState));
    }
    for len in 0..LEN {
        assert_eq!(State::decode(&d[..len]), Err(Error::InvalidState));
    }
    let mut oversized = d.to_vec();
    oversized.push(0);
    assert_eq!(State::decode(&oversized), Err(Error::InvalidState));
    let mut bad = s.clone();
    bad.token = bad.mint;
    assert_eq!(State::decode(&bad.encode()), Err(Error::InvalidState));
    assert_eq!(&d[180..212], &[6; 32]);
    let mut legacy = d;
    legacy[..8].copy_from_slice(b"SOLOSPL1");
    legacy[8] = 1;
    assert_eq!(State::decode(&legacy), Err(Error::InvalidState));
    let mut bad_owner = s.clone();
    bad_owner.recipient_owner = bad_owner.authority;
    assert_eq!(State::decode(&bad_owner.encode()), Err(Error::InvalidState));
    bad_owner.recipient_owner = [5; 32];
    bad_owner.backup = Some([5; 32]);
    assert_eq!(State::decode(&bad_owner.encode()), Err(Error::InvalidState));
    let mut dual = s;
    dual.backup = Some([5; 32]);
    assert_eq!(State::decode(&dual.encode()), Ok(dual));
}
#[test]
fn wire_arithmetic_and_seeds() {
    let mut create = vec![0];
    create.extend(1u64.to_le_bytes());
    create.push(0);
    assert_eq!(
        decode(&create),
        Ok(Instruction::Create {
            id: 1,
            backup: false
        })
    );
    create.push(0);
    assert_eq!(decode(&create), Err(Error::InvalidInstruction));
    for len in 0..9 {
        assert_eq!(decode(&[1; 9][..len]), Err(Error::InvalidInstruction));
    }
    assert_eq!(balances(1, 0, 1), Ok((0, 1)));
    assert_eq!(balances(1, 0, 0), Err(Error::ZeroAmount));
    assert_eq!(balances(0, 0, 1), Err(Error::InsufficientFunds));
    assert_eq!(balances(1, u64::MAX, 1), Err(Error::Overflow));
    let program = pin_address();
    let recipient = [2; 32];
    let mint = [3; 32];
    let actual = pda(&program, &recipient, &mint, 0x0102).unwrap();
    let expected = solana_address::Address::find_program_address(
        &[
            b"solo-spl-vault",
            &recipient,
            &mint,
            &0x0102u64.to_le_bytes(),
        ],
        &program,
    );
    assert_eq!(actual, expected);
}
fn pin_address() -> solana_address::Address {
    solana_address::Address::new_from_array([77; 32])
}

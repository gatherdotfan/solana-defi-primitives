//! Seed-replayable property campaigns against the actual sBPF ELF in LiteSVM.
//! These are randomized/model-based tests, not coverage-guided fuzzing. Fixture
//! corruption is isolated from reachable state-machine sequences and labelled.
use super::*;
use solana_instruction_error::InstructionError;
use solana_transaction_error::TransactionError;

thread_local! {
    static REPLAY_CONTEXT: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}

fn set_context(context: &str) {
    static HOOK: std::sync::Once = std::sync::Once::new();
    HOOK.call_once(|| {
        let prior = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            REPLAY_CONTEXT.with(|value| eprintln!("FUZZ_REPLAY {}", value.borrow()));
            prior(info);
        }));
    });
    REPLAY_CONTEXT.with(|value| *value.borrow_mut() = context.to_owned());
}

fn fixture(seed: u64) -> Fixture {
    set_context(&format!("fixture seed={seed}"));
    Fixture::seeded(seed)
}

fn send_case(
    f: &mut Fixture,
    instructions: &[Instruction],
    signers: &[usize],
    context: &str,
) -> TransactionResult {
    set_context(context);
    f.send(instructions, signers)
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }

    fn pick(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn setting(name: &str, default: usize) -> usize {
    std::env::var(name).map_or(default, |value| {
        let parsed = value.parse().expect("fuzz setting must be an integer");
        assert!(parsed > 0, "{name} must be positive");
        parsed
    })
}

fn seeds() -> Vec<u64> {
    let first = std::env::var("VAULT_FUZZ_SEED")
        .map_or(0x5641_554c_545f_5631, |s| s.parse().expect("decimal seed"));
    let mut rng = Rng(first);
    (0..setting("VAULT_FUZZ_SEEDS", 4))
        .map(|index| if index == 0 { first } else { rng.next() })
        .collect()
}

#[derive(Default)]
struct Stats {
    accepted: usize,
    rejected: usize,
    invoked: usize,
    max_cu: u64,
}

impl Stats {
    fn check(
        &mut self,
        result: TransactionResult,
        expected: bool,
        context: &str,
        instructions: &[Instruction],
        program: Address,
    ) {
        let (actual, meta) = match &result {
            Ok(meta) => (true, meta),
            Err(error) => {
                let TransactionError::InstructionError(index, code) = &error.err else {
                    panic!("{context}: rejection before contract execution: {error:?}");
                };
                assert_eq!(
                    usize::from(*index),
                    instructions.len() - 1,
                    "{context}: failure must be at the intended final instruction"
                );
                assert!(
                    matches!(
                        code,
                        InstructionError::InvalidArgument
                            | InstructionError::InvalidInstructionData
                            | InstructionError::InvalidAccountData
                            | InstructionError::AccountDataTooSmall
                            | InstructionError::InsufficientFunds
                            | InstructionError::IncorrectProgramId
                            | InstructionError::MissingRequiredSignature
                            | InstructionError::AccountAlreadyInitialized
                            | InstructionError::UninitializedAccount
                            | InstructionError::InvalidSeeds
                            | InstructionError::AccountNotRentExempt
                            | InstructionError::UnsupportedSysvar
                            | InstructionError::IllegalOwner
                            | InstructionError::ArithmeticOverflow
                    ) || *code == InstructionError::from(0x0000_000b_0000_0000_u64),
                    "{context}: unexpected runtime/contract error: {error:?}"
                );
                (false, &error.meta)
            }
        };
        assert_eq!(actual, expected, "{context}: unexpected result {result:?}");
        let expected_invocations = instructions
            .iter()
            .filter(|ix| ix.program_id == program)
            .count();
        let invoke = format!("Program {program} invoke [1]");
        let invocations = meta.logs.iter().filter(|line| **line == invoke).count();
        assert_eq!(
            invocations, expected_invocations,
            "{context}: Vault execution not reached"
        );
        if instructions.len() > 1 {
            let first_success = format!("Program {} success", instructions[0].program_id);
            assert!(
                meta.logs.contains(&first_success),
                "{context}: first instruction did not finish"
            );
        }
        self.accepted += usize::from(actual);
        self.rejected += usize::from(!actual);
        self.invoked += usize::from(invocations > 0);
        self.max_cu = self.max_cu.max(meta.compute_units_consumed);
    }

    fn report(&self, name: &str, seed: u64, classes: &[usize]) {
        assert!(
            classes.iter().all(|count| *count > 0),
            "unexercised input class"
        );
        println!(
            "FUZZ campaign={name} seed={seed} transactions={} accepted={} rejected={} executed={} max_cu={} classes={classes:?}",
            self.accepted + self.rejected, self.accepted, self.rejected, self.invoked, self.max_cu
        );
    }
}

fn tracked(f: &Fixture) -> Vec<Option<Account>> {
    [f.vault, f.owner, f.multisig]
        .into_iter()
        .chain(f.keys.iter().map(Signer::pubkey))
        .chain([f.outsider.pubkey()])
        .map(|address| f.svm.get_account(&address))
        .collect()
}

fn signer_indices(f: &Fixture, instructions: &[Instruction]) -> Vec<usize> {
    f.keys
        .iter()
        .chain(std::iter::once(&f.outsider))
        .enumerate()
        .filter_map(|(index, key)| {
            instructions
                .iter()
                .flat_map(|ix| &ix.accounts)
                .any(|meta| meta.pubkey == key.pubkey() && meta.is_signer)
                .then_some(index)
        })
        .collect()
}

fn deposit(f: &Fixture, amount: u64) -> Instruction {
    let mut data = 2_u32.to_le_bytes().to_vec();
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: SYSTEM,
        accounts: vec![
            AccountMeta::new(f.payer.pubkey(), true),
            AccountMeta::new(f.vault, false),
        ],
        data,
    }
}

fn expected_transfer(
    before: &[Option<Account>],
    deposited: u64,
    withdrawn: u64,
) -> Vec<Option<Account>> {
    let mut expected = before.to_vec();
    let vault = expected[0].as_mut().unwrap();
    vault.lamports = vault.lamports.checked_add(deposited).unwrap();
    vault.lamports = vault.lamports.checked_sub(withdrawn).unwrap();
    let owner = expected[1].as_mut().unwrap();
    owner.lamports = owner.lamports.checked_add(withdrawn).unwrap();
    expected
}

fn expected_creation(f: &Fixture, before: &[Option<Account>]) -> Vec<Option<Account>> {
    let mut expected = before.to_vec();
    let created = expected[0].as_mut().unwrap();
    created.owner = f.program;
    created.data = vec![0; STATE_SIZE];
    created.data[..8].copy_from_slice(&MAGIC.to_le_bytes());
    for (i, key) in f.keys.iter().enumerate() {
        created.data[8 + i * 32..40 + i * 32].copy_from_slice(key.pubkey().as_ref());
    }
    created.data[104..136].copy_from_slice(f.owner.as_ref());
    created.data[136] = f.vault_bump;
    expected
}

fn eligible_permissions(masks: [u8; 3]) -> bool {
    masks.iter().all(|mask| mask & 2 != 0 && mask & !7 == 0)
        && [(0, 1), (0, 2), (1, 2)]
            .iter()
            .all(|(a, b)| masks[*a] | masks[*b] == 7)
}

#[test]
fn fuzz_reachable_transaction_sequences() {
    const CLASSES: usize = 20;
    let steps = setting("VAULT_FUZZ_STEPS", 256).max(CLASSES);
    for seed in seeds() {
        let mut rng = Rng(seed);
        let mut f = fixture(seed);
        f.create();
        let initial = tracked(&f);
        let initial_total = u128::from(initial[0].as_ref().unwrap().lamports)
            + u128::from(initial[1].as_ref().unwrap().lamports);
        let mut total_deposits = 0_u128;
        let mut stats = Stats::default();
        let mut classes = [0; CLASSES];
        for step in 0..steps {
            let case = if step < CLASSES {
                step
            } else {
                rng.pick(CLASSES)
            };
            classes[case] += 1;
            let context = format!("stateful seed={seed} step={step} class={case}");
            let key = rng.pick(3);
            let before = tracked(&f);
            let available = before[0].as_ref().unwrap().lamports - f.reserve;
            let amount = rng.next() % (available + 1);
            let mut instructions = vec![f.withdraw_ix(f.keys[key].pubkey(), f.owner, amount)];
            let mut withdrawn = amount;
            let mut deposited = 0;
            let expected = match case {
                0 => {
                    deposited = 1 + rng.next() % 1_000_000;
                    withdrawn = 0;
                    instructions = vec![deposit(&f, deposited)];
                    true
                }
                1 => true,
                2 | 3 => {
                    withdrawn = if case == 2 { available } else { 0 };
                    instructions[0] = f.withdraw_ix(f.keys[key].pubkey(), f.owner, withdrawn);
                    true
                }
                4 | 5 => {
                    let invalid = if case == 4 { available + 1 } else { u64::MAX };
                    instructions[0] = f.withdraw_ix(f.keys[key].pubkey(), f.owner, invalid);
                    false
                }
                6 => {
                    instructions[0].accounts[2].pubkey = f.outsider.pubkey();
                    false
                }
                7 => {
                    instructions[0].accounts[0].pubkey = f.outsider.pubkey();
                    false
                }
                8 => {
                    instructions[0].accounts[0].is_signer = false;
                    false
                }
                9 => {
                    instructions[0].accounts[1].is_writable = false;
                    false
                }
                10 => {
                    instructions[0].accounts[2].is_writable = false;
                    false
                }
                11 => {
                    instructions[0].accounts[2].pubkey = f.vault;
                    false
                }
                12 => {
                    instructions[0]
                        .accounts
                        .push(AccountMeta::new_readonly(SYSTEM, false));
                    false
                }
                13 => {
                    instructions[0].data[0] = 2 + rng.pick(254) as u8;
                    false
                }
                14 => {
                    instructions[0].data.push(rng.next() as u8);
                    false
                }
                15 => {
                    let mut invalid = instructions[0].clone();
                    invalid.accounts[2].pubkey = f.outsider.pubkey();
                    instructions.push(invalid);
                    false
                }
                16 => {
                    instructions = vec![f.create_ix()];
                    false
                }
                17 => {
                    deposited = 1 + rng.next() % 1_000_000;
                    withdrawn = available + deposited;
                    instructions = vec![
                        deposit(&f, deposited),
                        f.withdraw_ix(f.keys[key].pubkey(), f.owner, withdrawn),
                    ];
                    true
                }
                18 => {
                    let remainder = available - amount;
                    instructions.push(f.withdraw_ix(
                        f.keys[(key + 1) % 3].pubkey(),
                        f.owner,
                        remainder,
                    ));
                    withdrawn = available;
                    true
                }
                19 => {
                    instructions.insert(0, deposit(&f, 100));
                    instructions[1].data.truncate(rng.pick(9));
                    false
                }
                _ => unreachable!(),
            };
            let signers = signer_indices(&f, &instructions);
            stats.check(
                send_case(&mut f, &instructions, &signers, &context),
                expected,
                &context,
                &instructions,
                f.program,
            );
            let expected_accounts = if expected {
                total_deposits += u128::from(deposited);
                expected_transfer(&before, deposited, withdrawn)
            } else {
                before
            };
            let after = tracked(&f);
            assert_eq!(
                after, expected_accounts,
                "{context}: exact account frame/rollback"
            );
            let vault = after[0].as_ref().unwrap();
            assert!(vault.lamports >= f.reserve, "{context}: reserve");
            assert_eq!(
                vault.data,
                initial[0].as_ref().unwrap().data,
                "{context}: immutable data"
            );
            assert_eq!(
                u128::from(vault.lamports) + u128::from(after[1].as_ref().unwrap().lamports),
                initial_total + total_deposits,
                "{context}: conservation"
            );
        }
        stats.report("stateful", seed, &classes);
    }
}

#[test]
fn fuzz_instruction_bytes_and_account_metas() {
    const CLASSES: usize = 16;
    let steps = setting("VAULT_FUZZ_MUTATIONS", 128).max(CLASSES);
    for seed in seeds() {
        let mut rng = Rng(seed ^ 0x4259_5445_53);
        let mut f = fixture(seed);
        f.create();
        let mut stats = Stats::default();
        let mut classes = [0; CLASSES];
        for step in 0..steps {
            let case = if step < CLASSES {
                step
            } else {
                rng.pick(CLASSES)
            };
            classes[case] += 1;
            let context = format!("bytes-metas seed={seed} step={step} class={case}");
            let before = tracked(&f);
            let available = before[0].as_ref().unwrap().lamports - f.reserve;
            let key = rng.pick(3);
            let mut ix = f.withdraw_ix(f.keys[key].pubkey(), f.owner, rng.next() % (available + 1));
            match case {
                0 => {}
                1 => ix.data = (0..rng.pick(513)).map(|_| rng.next() as u8).collect(),
                2 => ix.data.truncate(rng.pick(9)),
                3 => ix
                    .data
                    .extend((0..1 + rng.pick(64)).map(|_| rng.next() as u8)),
                4 => ix.data[0] = rng.next() as u8,
                5 => ix.data[1..].copy_from_slice(&rng.next().to_le_bytes()),
                6 => ix.accounts.truncate(rng.pick(3)),
                7 => ix
                    .accounts
                    .extend((0..1 + rng.pick(5)).map(|_| AccountMeta::new_readonly(SYSTEM, false))),
                8 => ix.accounts.swap(rng.pick(3), rng.pick(3)),
                9 => ix.accounts[0].is_signer = rng.pick(2) == 1,
                10 => ix.accounts[rng.pick(3)].is_writable = rng.pick(2) == 1,
                11 => ix.accounts[0].pubkey = f.outsider.pubkey(),
                12 => ix.accounts[1].pubkey = f.owner,
                13 => ix.accounts[2].pubkey = f.vault,
                14 => ix.accounts[2].pubkey = f.outsider.pubkey(),
                15 => {
                    ix.data = vec![rng.next() as u8; rng.pick(33)];
                    ix.accounts.truncate(rng.pick(4));
                }
                _ => unreachable!(),
            }
            let amount = if ix.data.len() == 9 {
                u64::from_le_bytes(ix.data[1..].try_into().unwrap())
            } else {
                0
            };
            let expected = ix.data.len() == 9
                && ix.data[0] == 1
                && ix.accounts.len() == 3
                && f.keys.iter().any(|k| k.pubkey() == ix.accounts[0].pubkey)
                && ix.accounts[0].is_signer
                && ix.accounts[1].pubkey == f.vault
                && ix.accounts[1].is_writable
                && ix.accounts[2].pubkey == f.owner
                && ix.accounts[2].is_writable
                && amount <= available
                && before[1]
                    .as_ref()
                    .unwrap()
                    .lamports
                    .checked_add(amount)
                    .is_some();
            let instructions = [ix];
            let signers = signer_indices(&f, &instructions);
            stats.check(
                send_case(&mut f, &instructions, &signers, &context),
                expected,
                &context,
                &instructions,
                f.program,
            );
            assert_eq!(
                tracked(&f),
                if expected {
                    expected_transfer(&before, 0, amount)
                } else {
                    before
                },
                "{context}"
            );
        }
        stats.report("bytes-metas", seed, &classes);
    }
}

#[test]
fn fuzz_creation_validation_and_squads_layout() {
    const CLASSES: usize = 32;
    let steps = setting("VAULT_FUZZ_MUTATIONS", 128).max(CLASSES);
    for seed in seeds() {
        let mut rng = Rng(seed ^ 0x4352_4541_5445);
        let mut f = fixture(seed);
        let base_vault = f.svm.get_account(&f.vault).unwrap();
        let base_owner = f.svm.get_account(&f.owner).unwrap();
        let base_multisig = f.svm.get_account(&f.multisig).unwrap();
        let mut stats = Stats::default();
        let mut classes = [0; CLASSES];
        for step in 0..steps {
            let case = if step < CLASSES {
                step
            } else {
                rng.pick(CLASSES)
            };
            classes[case] += 1;
            let context = format!("creation-fixture seed={seed} step={step} class={case}");
            let mut vault = base_vault.clone();
            let mut owner = base_owner.clone();
            let mut multisig = base_multisig.clone();
            let mut ix = f.create_ix();
            let expected = match case {
                0 => true,
                1 => {
                    multisig.data[72..74]
                        .copy_from_slice(&(3 + rng.pick(65533) as u16).to_le_bytes());
                    false
                }
                2 => {
                    multisig.data[74..78]
                        .copy_from_slice(&(1 + rng.next() as u32 / 2).to_le_bytes());
                    // Time lock belongs to the recipient wallet's spending policy.
                    true
                }
                3 => {
                    multisig.data[40 + rng.pick(32)] = 1 + rng.pick(255) as u8;
                    false
                }
                4 => {
                    multisig.data[96..100]
                        .copy_from_slice(&(4 + rng.next() as u32 / 2).to_le_bytes());
                    false
                }
                5 => {
                    multisig.data[rng.pick(8)] ^= 1 << rng.pick(8);
                    false
                }
                6 => {
                    multisig.owner = SYSTEM;
                    false
                }
                7 => {
                    multisig.data.truncate(rng.pick(199));
                    false
                }
                8 => {
                    multisig.data[95] ^= 1 << rng.pick(8);
                    false
                }
                9 => {
                    multisig.data[8 + rng.pick(32)] ^= 1 << rng.pick(8);
                    false
                }
                10 => {
                    multisig.data[100 + rng.pick(3) * 33 + rng.pick(32)] ^= 1 << rng.pick(8);
                    false
                }
                11 => {
                    let masks = [rng.next() as u8, rng.next() as u8, rng.next() as u8];
                    for (i, mask) in masks.iter().enumerate() {
                        multisig.data[132 + i * 33] = *mask;
                    }
                    eligible_permissions(masks)
                }
                12 => {
                    ix.accounts[3 + rng.pick(3)].is_signer = false;
                    false
                }
                13 => {
                    owner.owner = f.program;
                    false
                }
                14 => {
                    ix.accounts[0].pubkey = f.outsider.pubkey();
                    false
                }
                15 => {
                    vault.lamports = 1 + rng.next() % (f.reserve - 1);
                    false
                }
                16 => {
                    vault.owner = f.program;
                    vault.data = vec![0; STATE_SIZE];
                    false
                }
                17 => {
                    ix.data.push(rng.next() as u8);
                    false
                }
                18 => {
                    ix.accounts.truncate(rng.pick(8));
                    false
                }
                19 => {
                    owner.data = vec![rng.next() as u8; 1 + rng.pick(64)];
                    false
                }
                20 => {
                    ix.accounts[7].pubkey = f.outsider.pubkey();
                    false
                }
                21 => {
                    ix.accounts[6].pubkey = f.outsider.pubkey();
                    false
                }
                22 => {
                    ix.data[1] = 1 + rng.pick(255) as u8;
                    false
                }
                23 => {
                    vault.lamports = f.reserve;
                    true
                }
                24 => {
                    // Shift the stored bump/member vector into the Some layout.
                    multisig.data.copy_within(95..199, 127);
                    multisig.data[94] = 1;
                    multisig.data[95..127].copy_from_slice(f.outsider.pubkey().as_ref());
                    true
                }
                25 => {
                    multisig.data[94] = 2 + rng.pick(254) as u8;
                    false
                }
                26 => {
                    multisig.data[72..74].copy_from_slice(&(rng.pick(2) as u16).to_le_bytes());
                    false
                }
                27 => {
                    multisig.data[96..100].copy_from_slice(&(rng.pick(3) as u32).to_le_bytes());
                    false
                }
                28 => {
                    multisig.data.copy_within(95..199, 127);
                    multisig.data[94] = 1;
                    multisig.data[95..127].copy_from_slice(f.outsider.pubkey().as_ref());
                    multisig.data.truncate(199 + rng.pick(32));
                    false
                }
                29 => {
                    multisig.data.resize(231 + rng.pick(128), 0);
                    multisig.lamports = f
                        .svm
                        .minimum_balance_for_rent_exemption(multisig.data.len());
                    true
                }
                30 => true,
                31 => false,
                _ => unreachable!(),
            };
            f.svm.set_account(f.vault, vault).unwrap();
            f.svm.set_account(f.owner, owner).unwrap();
            f.svm.set_account(f.multisig, multisig).unwrap();
            let before = tracked(&f);
            let instructions = match case {
                30 => vec![deposit(&f, 100), ix],
                31 => vec![
                    ix,
                    f.withdraw_ix(f.keys[0].pubkey(), f.outsider.pubkey(), 1),
                ],
                _ => vec![ix],
            };
            let signers = signer_indices(&f, &instructions);
            stats.check(
                send_case(&mut f, &instructions, &signers, &context),
                expected,
                &context,
                &instructions,
                f.program,
            );
            let after = tracked(&f);
            if expected {
                let mut expected_accounts = expected_creation(&f, &before);
                if case == 30 {
                    expected_accounts[0].as_mut().unwrap().lamports += 100;
                }
                assert_eq!(
                    after, expected_accounts,
                    "{context}: exact initialization/frame"
                );
            } else {
                assert_eq!(after, before, "{context}: atomic rejection");
            }
        }
        stats.report("creation-fixture", seed, &classes);
    }
}

#[test]
fn fuzz_exhaustive_creation_permission_masks() {
    for seed in seeds() {
        let mut f = fixture(seed);
        let base_vault = f.svm.get_account(&f.vault).unwrap();
        let base_multisig = f.svm.get_account(&f.multisig).unwrap();
        let mut corpus = Vec::new();
        for a in 0..8 {
            for b in 0..8 {
                for c in 0..8 {
                    corpus.push([a, b, c]);
                }
            }
        }
        // Every unsupported permission bit, independently in every member slot.
        for member in 0..3 {
            for bit in 3..8 {
                let mut masks = [7; 3];
                masks[member] |= 1 << bit;
                corpus.push(masks);
            }
        }
        let mut stats = Stats::default();
        let mut classes = [0; 2];
        for masks in corpus {
            f.svm.set_account(f.vault, base_vault.clone()).unwrap();
            let mut multisig = base_multisig.clone();
            for (index, mask) in masks.iter().enumerate() {
                multisig.data[132 + index * 33] = *mask;
            }
            f.svm.set_account(f.multisig, multisig).unwrap();
            let before = tracked(&f);
            let expected = eligible_permissions(masks);
            classes[usize::from(expected)] += 1;
            let context = format!("permissions seed={seed} masks={masks:?}");
            let instructions = [f.create_ix()];
            stats.check(
                send_case(&mut f, &instructions, &[0, 1, 2], &context),
                expected,
                &context,
                &instructions,
                f.program,
            );
            assert_eq!(
                tracked(&f),
                if expected {
                    expected_creation(&f, &before)
                } else {
                    before
                },
                "{context}"
            );
        }
        stats.report("permissions", seed, &classes);
    }
}

#[test]
fn fuzz_withdrawal_arithmetic_boundaries() {
    for seed in seeds() {
        let mut f = fixture(seed);
        f.create();
        let base_vault = f.svm.get_account(&f.vault).unwrap();
        let base_owner = f.svm.get_account(&f.owner).unwrap();
        let balances = [
            1,
            f.reserve - 1,
            f.reserve,
            f.reserve + 1,
            u32::MAX as u64,
            u64::MAX - 1,
            u64::MAX,
        ];
        let destinations = [1, f.reserve, u32::MAX as u64, u64::MAX - 1, u64::MAX];
        let mut stats = Stats::default();
        let mut classes = [0; 7];
        for (index, balance) in balances.into_iter().enumerate() {
            for destination in destinations {
                let spendable = balance.saturating_sub(f.reserve);
                let amounts = [
                    0,
                    1,
                    spendable.saturating_sub(1),
                    spendable,
                    spendable.saturating_add(1),
                    u32::MAX as u64,
                    u64::MAX,
                ];
                for amount in amounts {
                    let context = format!("arithmetic seed={seed} balance={balance} recipient={destination} amount={amount}");
                    let mut vault = base_vault.clone();
                    vault.lamports = balance;
                    let mut owner = base_owner.clone();
                    owner.lamports = destination;
                    f.svm.set_account(f.vault, vault).unwrap();
                    f.svm.set_account(f.owner, owner).unwrap();
                    let before = tracked(&f);
                    let expected = u128::from(balance)
                        >= u128::from(amount) + u128::from(f.reserve)
                        && u128::from(destination) + u128::from(amount) <= u128::from(u64::MAX);
                    let ix = f.withdraw_ix(f.keys[index % 3].pubkey(), f.owner, amount);
                    let instructions = [ix];
                    stats.check(
                        send_case(&mut f, &instructions, &[index % 3], &context),
                        expected,
                        &context,
                        &instructions,
                        f.program,
                    );
                    assert_eq!(
                        tracked(&f),
                        if expected {
                            expected_transfer(&before, 0, amount)
                        } else {
                            before
                        },
                        "{context}"
                    );
                    classes[index] += 1;
                }
            }
        }
        stats.report("arithmetic-fixture", seed, &classes);
    }
}

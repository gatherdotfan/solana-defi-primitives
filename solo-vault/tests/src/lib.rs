use litesvm::{types::TransactionResult, LiteSVM};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solo_vault::{State, LEN};
pub const PROGRAM: Address = Address::new_from_array([77; 32]);
pub struct Harness {
    pub svm: LiteSVM,
    pub payer: Keypair,
    pub primary: Keypair,
    pub backup: Keypair,
    pub stranger: Keypair,
    pub recipient: Address,
    pub vault: Address,
    pub reserve: u64,
}
impl Default for Harness {
    fn default() -> Self {
        Self::new(0)
    }
}
impl Harness {
    pub fn new(id: u64) -> Self {
        let mut svm = LiteSVM::new();
        let path = std::env::var("SOLO_VAULT_SO").unwrap_or_else(|_| {
            format!(
                "{}/../program/target/deploy/solo_vault.so",
                env!("CARGO_MANIFEST_DIR")
            )
        });
        svm.add_program(
            PROGRAM,
            &std::fs::read(path).expect("build the sBPF binary first"),
        )
        .unwrap();
        let payer = Keypair::new();
        let primary = Keypair::new();
        let backup = Keypair::new();
        let stranger = Keypair::new();
        for k in [&payer, &primary, &backup, &stranger] {
            svm.airdrop(&k.pubkey(), 1_000_000_000).unwrap();
        }
        let recipient = Address::new_from_array([88; 32]);
        svm.set_account(
            recipient,
            Account {
                lamports: 1_000_000,
                ..Account::default()
            },
        )
        .unwrap();
        let vault = solo_vault::pda(&PROGRAM, recipient.as_array(), id)
            .unwrap()
            .0;
        let reserve = svm.minimum_balance_for_rent_exemption(LEN);
        Self {
            svm,
            payer,
            primary,
            backup,
            stranger,
            recipient,
            vault,
            reserve,
        }
    }
    // Preserve LiteSVM logs and metadata verbatim for test failure diagnostics.
    #[allow(clippy::result_large_err)]
    pub fn send(&mut self, ix: Instruction, keys: &[u8]) -> TransactionResult {
        self.svm.expire_blockhash();
        let mut signers = vec![&self.payer];
        for k in keys {
            signers.push(match k {
                0 => &self.primary,
                1 => &self.backup,
                _ => &self.stranger,
            });
        }
        let tx = Transaction::new_signed_with_payer(
            &[ix],
            Some(&self.payer.pubkey()),
            &signers,
            self.svm.latest_blockhash(),
        );
        self.svm.send_transaction(tx)
    }
    pub fn deposit(&mut self, amount: u64) {
        let ix = solana_system_interface::instruction::transfer(
            &self.stranger.pubkey(),
            &self.vault,
            amount,
        );
        self.send(ix, &[2]).unwrap();
    }
    pub fn create_ix(&self, id: u64, backup: bool) -> Instruction {
        let mut data = vec![0];
        data.extend(id.to_le_bytes());
        data.push(backup as u8);
        let mut accounts = vec![
            AccountMeta::new(self.vault, false),
            AccountMeta::new_readonly(self.recipient, false),
            AccountMeta::new_readonly(self.primary.pubkey(), true),
            AccountMeta::new_readonly(solo_vault::SYSTEM, false),
        ];
        if backup {
            accounts.push(AccountMeta::new_readonly(self.backup.pubkey(), true));
        }
        Instruction {
            program_id: PROGRAM,
            accounts,
            data,
        }
    }
    pub fn create(&mut self, id: u64, backup: bool) {
        self.send(
            self.create_ix(id, backup),
            if backup { &[0, 1] } else { &[0] },
        )
        .unwrap();
    }
    pub fn withdraw_ix(&self, amount: u64, key: u8) -> Instruction {
        let mut data = vec![1];
        data.extend(amount.to_le_bytes());
        let who = match key {
            0 => self.primary.pubkey(),
            1 => self.backup.pubkey(),
            _ => self.stranger.pubkey(),
        };
        Instruction {
            program_id: PROGRAM,
            accounts: vec![
                AccountMeta::new(self.vault, false),
                AccountMeta::new(self.recipient, false),
                AccountMeta::new_readonly(who, true),
            ],
            data,
        }
    }
    pub fn account(&self, address: Address) -> Account {
        self.svm.get_account(&address).unwrap()
    }
    pub fn state(&self) -> State {
        State::decode(&self.account(self.vault).data).unwrap()
    }
    pub fn reject(&mut self, ix: Instruction, keys: &[u8], code: u32) {
        let v = self.svm.get_account(&self.vault);
        let r = self.account(self.recipient);
        let err = self.send(ix, keys).unwrap_err();
        assert!(
            format!("{:?}", err.err).contains(&format!("Custom({code})")),
            "{err:?}"
        );
        assert_eq!(v, self.svm.get_account(&self.vault));
        assert_eq!(r, self.account(self.recipient));
    }
}

use litesvm::{types::TransactionResult, LiteSVM};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solo_spl_vault::{State, LEN};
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
    pub mint: Address,
    pub custody: Address,
    pub donor: Address,
}
impl Default for Harness {
    fn default() -> Self {
        Self::new(0)
    }
}
impl Harness {
    pub fn new(id: u64) -> Self {
        let mut svm = LiteSVM::new();
        let token_path = std::env::var("SOLO_SPL_TOKEN_SO")
            .expect("run scripts/verify.sh to select a pinned Token ELF");
        svm.add_program(solo_spl_vault::TOKEN, &std::fs::read(token_path).unwrap())
            .unwrap();
        let ata_path = std::env::var("SOLO_SPL_ATA_SO")
            .expect("run scripts/verify.sh to select a pinned ATA ELF");
        svm.add_program(
            Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"),
            &std::fs::read(ata_path).unwrap(),
        )
        .unwrap();
        let path = std::env::var("SOLO_SPL_VAULT_SO").unwrap_or_else(|_| {
            format!(
                "{}/../program/target/deploy/solo_spl_vault.so",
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
        let mint = Address::new_from_array([89; 32]);
        let custody = Address::new_from_array([90; 32]);
        let donor = Address::new_from_array([91; 32]);
        let vault = solo_spl_vault::pda(&PROGRAM, recipient.as_array(), mint.as_array(), id)
            .unwrap()
            .0;
        let reserve = svm.minimum_balance_for_rent_exemption(LEN);
        let mut mint_data = vec![0; 82];
        mint_data[..4].copy_from_slice(&1u32.to_le_bytes());
        mint_data[4..36].copy_from_slice(stranger.pubkey().as_ref());
        mint_data[36..44].copy_from_slice(&1_000_000u64.to_le_bytes());
        mint_data[44] = 6;
        mint_data[45] = 1;
        mint_data[46..50].copy_from_slice(&1u32.to_le_bytes());
        mint_data[50..82].copy_from_slice(stranger.pubkey().as_ref());
        svm.set_account(
            mint,
            Account {
                lamports: svm.minimum_balance_for_rent_exemption(82),
                data: mint_data,
                owner: solo_spl_vault::TOKEN,
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        for (address, owner, amount) in [
            (recipient, Address::new_from_array([92; 32]), 0u64),
            (custody, vault, 0),
            (donor, stranger.pubkey(), 1_000_000),
        ] {
            let mut data = vec![0; 165];
            data[..32].copy_from_slice(mint.as_ref());
            data[32..64].copy_from_slice(owner.as_ref());
            data[64..72].copy_from_slice(&amount.to_le_bytes());
            data[108] = 1;
            svm.set_account(
                address,
                Account {
                    lamports: svm.minimum_balance_for_rent_exemption(165),
                    data,
                    owner: solo_spl_vault::TOKEN,
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();
        }
        svm.set_account(
            vault,
            Account {
                lamports: reserve,
                ..Account::default()
            },
        )
        .unwrap();
        Self {
            mint,
            custody,
            donor,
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
        let mut data = vec![12];
        data.extend(amount.to_le_bytes());
        data.push(6);
        let ix = Instruction {
            program_id: solo_spl_vault::TOKEN,
            accounts: vec![
                AccountMeta::new(self.donor, false),
                AccountMeta::new_readonly(self.mint, false),
                AccountMeta::new(self.custody, false),
                AccountMeta::new_readonly(self.stranger.pubkey(), true),
            ],
            data,
        };
        self.send(ix, &[2]).unwrap();
    }
    pub fn balance(&self, address: Address) -> u64 {
        u64::from_le_bytes(self.account(address).data[64..72].try_into().unwrap())
    }
    pub fn create_ix(&self, id: u64, backup: bool) -> Instruction {
        let mut data = vec![0];
        data.extend(id.to_le_bytes());
        data.push(backup as u8);
        let mut accounts = vec![
            AccountMeta::new(self.vault, false),
            AccountMeta::new_readonly(self.recipient, false),
            AccountMeta::new_readonly(self.mint, false),
            AccountMeta::new_readonly(self.custody, false),
            AccountMeta::new_readonly(self.primary.pubkey(), true),
            AccountMeta::new_readonly(solo_spl_vault::TOKEN, false),
            AccountMeta::new_readonly(solo_spl_vault::SYSTEM, false),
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
                AccountMeta::new_readonly(self.vault, false),
                AccountMeta::new(self.recipient, false),
                AccountMeta::new_readonly(self.mint, false),
                AccountMeta::new(self.custody, false),
                AccountMeta::new_readonly(who, true),
                AccountMeta::new_readonly(solo_spl_vault::TOKEN, false),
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
        let c = self.account(self.custody);
        let d = self.account(self.donor);
        let err = self.send(ix, keys).unwrap_err();
        assert!(
            format!("{:?}", err.err).contains(&format!("Custom({code})")),
            "{err:?}"
        );
        assert_eq!(v, self.svm.get_account(&self.vault));
        assert_eq!(r, self.account(self.recipient));
        assert_eq!(c, self.account(self.custody));
        assert_eq!(d, self.account(self.donor));
    }
}

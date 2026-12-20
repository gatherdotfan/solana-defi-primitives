# Test-only nested CPI caller

This permissionless fixture signs for two of its PDAs and forwards instructions
to the Solo Vault test ID `[77; 32]`. It deliberately has no user authorization
policy. **Do not deploy it as a production authority or use it to protect funds.**

The host integration tests load its compiled ELF into LiteSVM, never a native
processor. PDA seeds are `[b"authority", &[role]]`, with role 0 for primary and
1 for backup. The caller derives canonical bumps internally.

Accounts are the target instruction's accounts followed by the executable Solo
Vault program. Data is one mode byte followed by the target instruction payload.
Mode bits select primary signing (1), backup signing (2), deliberately requested
signer escalation without seeds (4), and deliberately requested writable-vault
escalation (8). Zero signs no PDA. Transaction signatures are forwarded normally.
These negative modes exist only to test runtime privilege checks.

Run `../../scripts/verify.sh` from this directory, or follow VERIFICATION.md at
the primitive root. The script builds both programs and runs the host tests.

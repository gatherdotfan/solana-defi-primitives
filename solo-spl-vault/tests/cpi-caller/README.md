# Test-only nested CPI caller

Permissionless forwarding fixture, not a production authority policy. Build with
`cargo build-sbf --manifest-path Cargo.toml`. Tests load the same ELF at two
program IDs to verify PDA authority isolation.

Forward 6–8 vault accounts and the executable target program. Prefix the vault
payload with mode bits: 1 signs primary PDA, 2 signs backup PDA, 4 requests an
unsigned PDA signature, 8 requests writable state (privilege escalation test).
PDA seeds are `[b"authority", [role]]`, role 0 or 1. Target fixture ID is `[77;32]`.

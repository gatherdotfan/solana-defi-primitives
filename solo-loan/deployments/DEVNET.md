# Solo Loan devnet deployment

This record identifies a devnet deployment, not a production approval or security
certification. Upgrade authority was retained; check its current value on-chain.

| Field                      | Value                                                              |
| -------------------------- | ------------------------------------------------------------------ |
| Program                    | `62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV`                     |
| ProgramData                | `AQrUP9Yv2LqtvWgHK5qeBL164PWyZXX6FyvMG2AUKD2n`                     |
| Source commit              | `21f7678f0e615e741f19f689af288bbef5ce11ac`                         |
| Recorded upgrade authority | `7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq`                     |
| Deployment slot            | `535490310`                                                        |
| ELF SHA-256                | `43ec6d0bc0f48b374eee2ed85937463cbe8f06a173507edc57e00d08809195f5` |

[Public deployment record](devnet-v3-2026-12-21.json) ·
[Program on Explorer](https://explorer.solana.com/address/62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV?cluster=devnet)

The web app's **Verify** page compares current deployed bytes with a recorded
release hash or an explicitly reproduced source build. See
[reproduction instructions](../../web-app/LOAN-EVIDENCE.md). A hash match establishes
byte identity within the stated tool and RPC trust boundary; it does not prove
contract safety or permanence while upgrades remain possible.

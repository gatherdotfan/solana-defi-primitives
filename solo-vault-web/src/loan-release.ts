// Public pins, never a successful verification result. Revisit as a unit after an upgrade.
export const release = {
  name: "Solo Loan",
  directory: "solo-loan",
  allocation: 47072,
  repository: "https://github.com/gatherdotfan/solana-defi-primitives",
  source: "21f7678f0e615e741f19f689af288bbef5ce11ac",
  compared: "81ec058bde7046fc8849b1b8180632435484998b",
  candidate: "3deb3e8aca9590dd37f4a39b365066262cdb74ef",
  record: "255a8d7db079ca99eb347ef5e73c9cf77aeabf42",
  programTree: "92aad5eb918fe1e3fc819976bb874253f20f5ce8",
  program: "62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV",
  data: "AQrUP9Yv2LqtvWgHK5qeBL164PWyZXX6FyvMG2AUKD2n",
  loader: "BPFLoaderUpgradeab1e11111111111111111111111",
  authority: "7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq",
  deployed: 535490310,
  bytes: 47072,
  sha256: "43ec6d0bc0f48b374eee2ed85937463cbe8f06a173507edc57e00d08809195f5",
  lock: "a0c2601f08b6e3da29355fff9fd89da6226fc7d226c8a000ae014663b7b92cee",
  tools:
    "Rust/Cargo 1.100.0 · cargo-build-sbf 4.1.0 · platform-tools v1.54 · sBPF rustc 1.89.0",
  command:
    "cargo build-sbf --offline --arch v3 --manifest-path program/Cargo.toml -- --locked --features devnet",
} as const;
export const vaultRelease = {
  name: "Solo Vault",
  directory: "solo-vault",
  repository: release.repository,
  source: "9299cc95cd223e704ccef2ae659a026c1c435930",
  compared: "81ec058bde7046fc8849b1b8180632435484998b",
  record: "43dc9101143b60760176cff0d5c29bd8eae01a1d",
  programTree: "5b8ffa43488229950e8988a77c35fcad782469db",
  program: "GfwsbvZxLU4Jyyw7StcFBzTAvMh7ztPdn9VkYZE4xLgw",
  data: "FzNTFj9YyFDbJd9NGBCbrcTJi77sx5wFV83kacFqPytx",
  loader: "BPFLoaderUpgradeab1e11111111111111111111111",
  authority: "7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq",
  deployed: 535218251,
  bytes: 16560,
  allocation: 19984,
  payloadHash:
    "799dffc964071ab1290f48f0bf26392fe06ec7f4c46ece1ef75c74787578e5bc",
  sha256: "ee60d39017b8d6b0b5a163a01a587a0524a4e5948806e63b05925db8fd20963d",
  lock: "37a275ca636d99fa11b283f509666e3737b6cd464dc84ae30284f21e30cd29e7",
  tools:
    "Rust/Cargo 1.100.0 · cargo-build-sbf 4.5.0 · platform-tools v1.57 · sBPF rustc 1.95.0-dev (ae660768a)",
  command:
    "cargo build-sbf --offline --arch v3 --tools-version v1.57 --no-rustup-override --manifest-path program/Cargo.toml -- --locked",
} as const;
export type Release = typeof release | typeof vaultRelease;
export const vaultSourceURL =
  vaultRelease.repository + "/tree/" + vaultRelease.source + "/solo-vault";
export const vaultRecordURL =
  vaultRelease.repository +
  "/blob/" +
  vaultRelease.record +
  "/solo-vault-web/audit/ARTIFACT-REVIEW.md";
export type Rebuild = {
  source: string;
  tree: string;
  lock: string;
  command: string;
  tools: string;
  sha256: string;
  bytes: number;
  builtAt: string;
};
export const sourceURL =
  release.repository + "/tree/" + release.source + "/solo-loan";
export const recordURL =
  release.repository +
  "/blob/" +
  release.record +
  "/solo-loan/deployments/devnet-v3-2026-12-21.json";

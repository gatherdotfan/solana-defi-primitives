// Public pins, never a successful verification result. Revisit as a unit after an upgrade.
export const release = {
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

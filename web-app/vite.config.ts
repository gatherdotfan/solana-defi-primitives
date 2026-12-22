import { defineConfig } from "vite";
import { fileURLToPath } from "node:url";

import { vaultRelease } from "./src/loan-release.ts";
import { rebuild } from "./scripts/rebuild-loan.ts";

export default defineConfig(({ mode, command }) => ({
  define: {
    __VAULT_REBUILD__: JSON.stringify(
      command === "build" && mode === "program-evidence"
        ? rebuild(vaultRelease)
        : null,
    ),
    __LOAN_REBUILD__: JSON.stringify(
      command === "build" &&
        ["program-evidence", "loan-evidence"].includes(mode)
        ? rebuild()
        : null,
    ),
  },
  server: {
    host: "127.0.0.1",
    // Same-origin proxy for local development. Destination is fixed to public devnet.
    proxy: {
      "/rpc": {
        target: "https://api.devnet.solana.com",
        changeOrigin: true,
        rewrite: () => "/",
      },
    },
    fs: { strict: true, allow: [fileURLToPath(new URL(".", import.meta.url))] },
  },
}));

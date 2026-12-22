import { defineConfig } from "vite";
import { fileURLToPath } from "node:url";

import { rebuild } from "./scripts/rebuild-loan.ts";

export default defineConfig(({ mode, command }) => ({
  define: {
    __LOAN_REBUILD__: JSON.stringify(
      command === "build" && mode === "loan-evidence" ? rebuild() : null,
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

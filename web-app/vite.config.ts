import { defineConfig, type ViteDevServer } from "vite";
import { fileURLToPath } from "node:url";

import { rebuild } from "./scripts/rebuild-loan.ts";

// Vite has no independent verification transport. Match the production
// browse-only signal without reading credentials or exposing a second proxy.
function browseOnly({ middlewares }: Pick<ViteDevServer, "middlewares">) {
  middlewares.use("/witness", (_req, res) => {
    res.setHeader("X-Solo-Verification", "unconfigured");
    res.setHeader("Cache-Control", "no-store");
    res.statusCode = 503;
    res.end();
  });
}

export default defineConfig(({ mode, command }) => ({
  plugins: [
    {
      name: "browse-only",
      configureServer: browseOnly,
      configurePreviewServer: browseOnly,
    },
  ],
  define: {
    __LOAN_REBUILD__: JSON.stringify(
      command === "build" && mode === "program-evidence" ? rebuild() : null,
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

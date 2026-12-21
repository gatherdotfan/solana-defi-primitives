import { publicAddress } from "./rpc";

export type Route =
  | { page: "home" }
  | { page: "list"; wallet?: string }
  | { page: "loans" }
  | { page: "create" }
  | { page: "details"; address: string }
  | { page: "missing" };

export function parseRoute(url: URL): Route {
  const path = url.pathname.replace(/\/$/, "");
  try {
    if (!path && !url.searchParams.has("wallet")) return { page: "home" };
    if (path === "/vaults" || !path) {
      const wallet = url.searchParams.get("wallet");
      return wallet === null
        ? { page: "list" }
        : { page: "list", wallet: publicAddress(wallet) };
    }
    if (path === "/loans") return { page: "loans" };
    if (path === "/vaults/new") return { page: "create" };
    const match = /^\/vaults\/([^/]+)$/.exec(path);
    if (match) return { page: "details", address: publicAddress(match[1]) };
  } catch {
    // Invalid addresses must not default to the active wallet.
  }
  return { page: "missing" };
}

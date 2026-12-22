import { publicAddress } from "./rpc";

export type Route =
  | { page: "home" }
  | { page: "list"; wallet?: string }
  | { page: "verify" }
  | { page: "loans" }
  | { page: "myLoans" }
  | { page: "loanOffers" }
  | { page: "newLoan" }
  | { page: "loan"; address: string }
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
    if (path === "/verify") return { page: "verify" };
    if (path === "/loans") return { page: "loans" };
    if (path === "/loans/offers") return { page: "loanOffers" };
    if (path === "/loans/mine") return { page: "myLoans" };
    if (path === "/loans/new") return { page: "newLoan" };
    const loan = /^\/loans\/([^/]+)$/.exec(path);
    if (loan) return { page: "loan", address: publicAddress(loan[1]) };
    if (path === "/vaults/new") return { page: "create" };
    const match = /^\/vaults\/([^/]+)$/.exec(path);
    if (match) return { page: "details", address: publicAddress(match[1]) };
  } catch {
    // Invalid addresses must not default to the active wallet.
  }
  return { page: "missing" };
}

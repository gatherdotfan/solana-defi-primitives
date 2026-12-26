import { publicAddress } from "./rpc";

export type Route =
  | { page: "home" }
  | { page: "verify" }
  | { page: "terms" }
  | { page: "loans" }
  | { page: "myLoans" }
  | { page: "newLoan" }
  | { page: "loan"; address: string }
  | { page: "missing" };

export function parseRoute(url: URL): Route {
  const path = url.pathname.replace(/\/$/, "");
  if (!path) return { page: "home" };
  if (path === "/verify") return { page: "verify" };
  if (path === "/terms") return { page: "terms" };
  // The new program has no offers for one wallet. Keep old links working.
  if (path === "/loans" || path === "/loans/offers") return { page: "loans" };
  if (path === "/loans/mine") return { page: "myLoans" };
  if (path === "/loans/new") return { page: "newLoan" };
  const loan = /^\/loans\/([^/]+)$/.exec(path);
  try {
    if (loan) return { page: "loan", address: publicAddress(loan[1]) };
  } catch {
    // Not an address.
  }
  return { page: "missing" };
}

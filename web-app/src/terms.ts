import type { Op } from "./loan-data";

// The date of the terms in index.html. Change it with every change of their text:
// users are then asked again. A test compares the text with this date.
export const TERMS_VERSION = "2026-12-26";
export const TERMS_KEY = "solo-loan:devnet:terms";

// Terms are asked for before a new offer or a new loan. They never stand between
// a person and the end of a loan that they already have, also in a new browser.
export const mustAgree = (agreed: string | null, op: Op) =>
  agreed !== TERMS_VERSION && (op === "create" || op === "accept");

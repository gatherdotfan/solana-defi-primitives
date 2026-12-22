BEGIN;
CREATE SCHEMA IF NOT EXISTS chain;
REVOKE ALL ON SCHEMA chain FROM PUBLIC;
DO $$
DECLARE r text;
BEGIN
  FOREACH r IN ARRAY ARRAY['chain_reader','chain_worker','chain_hook'] LOOP
    IF NOT EXISTS (SELECT FROM pg_roles WHERE rolname=r) THEN
      EXECUTE format('CREATE ROLE %I NOLOGIN',r);
    END IF;
  END LOOP;
END $$;

CREATE TABLE IF NOT EXISTS chain.runs (
  generation text PRIMARY KEY, scope text NOT NULL, active boolean NOT NULL DEFAULT false,
  checkpoint bigint, clock bigint, reserve numeric(20), synced timestamptz, degraded boolean DEFAULT false
);
ALTER TABLE chain.runs ADD COLUMN IF NOT EXISTS progress jsonb NOT NULL DEFAULT '{}';
CREATE UNIQUE INDEX IF NOT EXISTS published ON chain.runs(scope) WHERE active;
CREATE TABLE IF NOT EXISTS chain.accounts (
  generation text REFERENCES chain.runs, program text, address text COLLATE "C",
  seq bigint GENERATED ALWAYS AS IDENTITY UNIQUE, slot bigint NOT NULL, data text NOT NULL,
  lamports numeric(20) NOT NULL, borrower text, lender text, payer text, invited text,
  authority text, backup text, recipient text,
  phase text, principal text, collateral text, deadline bigint, maturity bigint, ended bigint,
  refund numeric(20), pending numeric(20),
  terms text, terms_slot bigint, origin text, origin_slot bigint,
  before_sig text, head_sig text, collecting text, scanned boolean DEFAULT false, gap boolean DEFAULT false,
  next_scan timestamptz DEFAULT now(), errors int DEFAULT 0,
  PRIMARY KEY(generation,program,address)
);
CREATE INDEX IF NOT EXISTS invites ON chain.accounts(generation,program,invited,deadline,address) WHERE phase='Open';
CREATE INDEX IF NOT EXISTS loans_by_borrower ON chain.accounts(generation,borrower,address);
CREATE INDEX IF NOT EXISTS loans_by_lender ON chain.accounts(generation,lender,address);
CREATE INDEX IF NOT EXISTS loans_by_payer ON chain.accounts(generation,payer,address);
CREATE INDEX IF NOT EXISTS portfolio ON chain.accounts(generation,address);
CREATE INDEX IF NOT EXISTS vault_primary ON chain.accounts(generation,authority,address);
CREATE INDEX IF NOT EXISTS vault_backup ON chain.accounts(generation,backup,address);
CREATE INDEX IF NOT EXISTS vault_recipient ON chain.accounts(generation,recipient,address);
CREATE INDEX IF NOT EXISTS sweep ON chain.accounts(generation,next_scan,seq);
CREATE TABLE IF NOT EXISTS chain.events (
  generation text, program text, address text, signature text, ix int, slot bigint NOT NULL,
  seq bigint GENERATED ALWAYS AS IDENTITY UNIQUE,
  occurred bigint, kind text NOT NULL, amount numeric(20),
  PRIMARY KEY(generation,program,address,signature,ix),
  FOREIGN KEY(generation,program,address) REFERENCES chain.accounts
);
CREATE INDEX IF NOT EXISTS timeline ON chain.events(generation,address,slot DESC,seq DESC);
CREATE TABLE IF NOT EXISTS chain.inbox (
  scope text, signature text, received timestamptz DEFAULT now(),
  retry timestamptz DEFAULT now(), attempts int DEFAULT 0, outcome text,
  PRIMARY KEY(scope,signature)
);
CREATE INDEX IF NOT EXISTS due ON chain.inbox(scope,retry) WHERE outcome IS NULL;
CREATE OR REPLACE FUNCTION chain.accept(s text, batch text[]) RETURNS void
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog AS $$
BEGIN
  IF cardinality(batch) NOT BETWEEN 1 AND 32 OR NOT EXISTS
    (SELECT FROM chain.runs WHERE scope=s AND active) OR EXISTS
    (SELECT FROM unnest(batch) a WHERE a IS NULL OR a !~ '^[1-9A-HJ-NP-Za-km-z]{64,88}$')
  THEN RAISE EXCEPTION 'invalid delivery'; END IF;
  PERFORM pg_advisory_xact_lock(601183);
  INSERT INTO chain.inbox(scope,signature) SELECT s,unnest(batch) ON CONFLICT DO NOTHING;
  IF EXISTS(SELECT FROM chain.inbox OFFSET 10000) THEN RAISE EXCEPTION 'queue full'; END IF;
END $$;
REVOKE ALL ON FUNCTION chain.accept(text,text[]) FROM PUBLIC;
GRANT USAGE ON SCHEMA chain TO chain_reader,chain_worker,chain_hook;
GRANT EXECUTE ON FUNCTION chain.accept(text,text[]) TO chain_hook;
GRANT SELECT ON chain.runs,chain.accounts,chain.events TO chain_reader,chain_worker;
GRANT INSERT,UPDATE ON chain.runs,chain.accounts TO chain_worker;
GRANT INSERT ON chain.events TO chain_worker;
GRANT SELECT,UPDATE,DELETE ON chain.inbox TO chain_worker;
GRANT USAGE ON ALL SEQUENCES IN SCHEMA chain TO chain_worker;
COMMIT;

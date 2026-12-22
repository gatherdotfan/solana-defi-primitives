export function providers(keys) {
  window.addEventListener("wallet-standard:app-ready", ({ detail }) => {
    window.approvals = [];
    window.connectionRequests = [];
    window.setProviderAccounts = {};
    keys.forEach(([name, address], i) => {
      const account = {
        address,
        chains: ["solana:devnet"],
        features: ["solana:signTransaction"],
      };
      const wallet = {
        name,
        accounts: sessionStorage.getItem("mock-connect") ? [] : [account],
        features: {
          "standard:connect": {
            connect: async (options) => {
              window.connectionRequests.push({
                name,
                silent: options?.silent === true,
              });
              if (window.failConnect)
                throw new Error("CONNECTION_PROVIDER_INTERNAL");
              if (window.delayConnect)
                await new Promise((resolve) => {
                  window.completeConnect = resolve;
                });
              if (sessionStorage.getItem("mock-connect") === "locked")
                throw new Error("Wallet locked");
              wallet.accounts = [account];
              if (window.reconnectPhantom && name === "Phantom")
                window.choosePhantom(address);
              return { accounts: wallet.accounts };
            },
          },
          "standard:events": {
            on: (_, notify) => {
              const update = (addresses, notifyChange = true) => {
                wallet.accounts = addresses.map((address) => ({
                  ...account,
                  address,
                }));
                if (notifyChange) notify({ accounts: wallet.accounts });
              };
              window.setProviderAccounts[name] = update;
              if (i === 0)
                window.switchWallet = (address) =>
                  update(address ? [address] : []);
              return () => {
                delete window.setProviderAccounts[name];
              };
            },
          },
          "solana:signTransaction": {
            supportedTransactionVersions: [0],
            signTransaction: async ({
              account: signer,
              transaction,
              chain,
            }) => {
              window.approvals.push(name);
              if (window.pauseApproval)
                await new Promise((resolve) => {
                  window.releaseApproval = resolve;
                });
              if (window.rejectLoan)
                throw Error("Wallet rejected SIGNER_INTERNAL");
              const signedTransaction = new Uint8Array(
                await window.signFixture(
                  signer.address,
                  chain,
                  Array.from(transaction),
                ),
              );
              if (window.alterMessage)
                signedTransaction[signedTransaction.length - 1] ^= 1;
              if (window.invalidSignature) signedTransaction[1] ^= 1;
              if (window.alterFirst && i === 1) signedTransaction[1] ^= 1;
              return [{ signedTransaction }];
            },
          },
        },
      };
      detail.register(wallet);
    });
  });
}

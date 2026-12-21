# Sourced by verification launchers; no runtime configuration is added on chain.
export LOAN_PROFILE="${LOAN_PROFILE:-local}"
loan_features=()
case "$LOAN_PROFILE" in
  local) ;;
  devnet) loan_features=(--features devnet) ;;
  *) echo "Unsupported LOAN_PROFILE: $LOAN_PROFILE" >&2; exit 1 ;;
esac

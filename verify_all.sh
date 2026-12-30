#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"

PYTHON_ONLY=0
for arg in "$@"; do
  case "$arg" in
    --python-only) PYTHON_ONLY=1 ;;
    -h|--help)
      echo "Usage: ./verify_all.sh [--python-only]"
      echo "  --python-only  Run all Python deterministic verifiers without compiling C++/Lean."
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

# Pick Python 3.10+ (needed for int.bit_count in verify_r4.py and verify_witnesses_exact.py)
PY=""
for cand in python3.12 python3.11 python3.10 /opt/homebrew/bin/python3.12 /opt/homebrew/bin/python3.11 /opt/homebrew/bin/python3.10 python3; do
  if command -v "$cand" >/dev/null 2>&1; then
    if "$cand" -c 'import sys; raise SystemExit(0 if sys.version_info >= (3, 10) else 1)'; then
      PY="$cand"
      break
    fi
  fi
done
if [ -z "$PY" ]; then
  echo "ERROR: Python 3.10 or newer is required." >&2
  exit 1
fi
echo "Using Python: $PY ($("$PY" --version))"

echo ""
echo "[1/4] Running scripts/diagrams_v2.py (1,826 exact r=3 local records)..."
TMP_RECEIPTS="$(mktemp)"
trap 'rm -f "$TMP_RECEIPTS"' EXIT
"$PY" scripts/diagrams_v2.py > "$TMP_RECEIPTS"
EXPECTED_REC_LINE="PASS total records 1826 SHA256 41052adac2ef61d8f166e427062fb346b1f74dbb24c29cc2f012f84075c057f7"
EXPECTED_TBL_LINE="SHA256 tables 06c2a4d236196be1d0b3d887ca8ebfeeb0d124274c03bf5e4bf3c96e9853dc03"
if ! grep -qxF "$EXPECTED_REC_LINE" "$TMP_RECEIPTS"; then
  echo "ERROR: diagrams_v2.py record digest mismatch" >&2
  tail -n 5 "$TMP_RECEIPTS" >&2
  exit 1
fi
if ! grep -qxF "$EXPECTED_TBL_LINE" "$TMP_RECEIPTS"; then
  echo "ERROR: diagrams_v2.py tables digest mismatch" >&2
  exit 1
fi
echo "PASS diagrams_v2.py (1,826 exact records, SHA-256: 41052adac2ef61d8...5c057f7)"

echo ""
echo "[2/4] Running scripts/verify_r4.py (general r >= 4 finite identities & exponent margins)..."
"$PY" scripts/verify_r4.py

echo ""
echo "[3/4] Running scripts/verify_witnesses_exact.py (exact r=3 check of q = 4..12)..."
"$PY" scripts/verify_witnesses_exact.py data/record_witnesses_q4_to_q12.json

echo ""
echo "[4/4] Running scripts/verify_r4_witnesses_exact.py (exact r=4 Rule-B check of q = 5..9)..."
"$PY" scripts/verify_r4_witnesses_exact.py data/record_r4_witnesses.json

if [ "$PYTHON_ONLY" -eq 1 ]; then
  echo ""
  echo "ALL PYTHON VERIFICATION CHECKS PASSED."
  exit 0
fi

echo ""
echo "[5/6] Compiling and running C++/GMP witness verifiers (r=3 and r=4)..."
TMP_BIN="$(mktemp)"
TMP_BIN_R4="$(mktemp)"
trap 'rm -f "$TMP_RECEIPTS" "$TMP_BIN" "$TMP_BIN_R4"' EXIT
g++ -O3 -std=c++20 scripts/verify_witnesses_gmp.cpp -lgmpxx -lgmp -o "$TMP_BIN"
"$TMP_BIN" data/record_witnesses_q4_to_q12.json
g++ -O3 -std=c++20 scripts/verify_r4_witnesses_gmp.cpp -lgmpxx -lgmp -o "$TMP_BIN_R4"
"$TMP_BIN_R4" data/record_r4_witnesses.json

echo ""
echo "[6/6] Building and checking Lean 4.37.0 companion formalization (lean/)..."
(
  cd lean
  lake build
  lake env leanchecker FractionalCliqueThreshold
  lake env leanchecker Audit
)
echo ""
echo "ALL VERIFICATION CHECKS (PYTHON + C++/GMP + LEAN 4) PASSED."

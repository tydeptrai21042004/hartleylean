#!/usr/bin/env bash
# Cài mọi thứ cần thiết, biên dịch toàn bộ chứng minh, kiểm tra tiên đề và các chứng chỉ số.
#   bash run_all.sh            # tất cả
#   bash run_all.sh KQ7_4_DinhLy_app_lip   # chỉ một số file (cùng các file chúng import)
# Chạy được trên Linux, macOS, Google Colab và Git Bash / WSL trên Windows.
set -uo pipefail
cd "$(dirname "$0")" || exit 1
mkdir -p results
export PATH="$HOME/.elan/bin:$PATH"
step() { printf '\n=== %s ===\n' "$*"; }

step "1/5 Lean toolchain ($(cat lean-toolchain))"
if ! command -v lake >/dev/null 2>&1; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none || { echo "Không cài được elan"; exit 1; }
fi
lake --version || exit 1

step "2/5 Mathlib v4.35.0 (tải bản dựng sẵn)"
if [ "${SKIP_CACHE:-0}" != 1 ]; then
  lake exe cache get || { echo "Thử lại lần hai..."; lake exe cache get; } \
    || { echo "Không tải được Mathlib dựng sẵn. Đặt SKIP_CACHE=1 để tự biên dịch (rất lâu)."; exit 1; }
fi

step "3/5 Biên dịch các chứng minh"
lake build "$@" 2>&1 | tee results/build.log | grep -E --line-buffered '(Built|Replayed|Building) KQ|^error|error:|Build completed|Some required'
rc_build=${PIPESTATUS[0]}

step "4/5 Kiểm tra từng khai báo đã biên dịch (tiên đề, sorry)"
lake env lean --run scripts/Audit.lean .lake/build/lib/lean/KQ*.olean | tee results/audit.txt
rc_audit=${PIPESTATUS[0]}

PY=python3; command -v python3 >/dev/null 2>&1 || PY=python
step "5/5 Chứng chỉ số cho beta"
if ! $PY -c 'import flint, numpy' 2>/dev/null; then
  $PY -m pip install -q numpy python-flint || $PY -m pip install -q --break-system-packages numpy python-flint
fi
$PY numerics/verify_beta.py | tee results/numerics.txt
rc_num=${PIPESTATUS[0]}

step "Tổng kết"
$PY scripts/report.py "$rc_build" "$rc_audit" "$rc_num" "$@"

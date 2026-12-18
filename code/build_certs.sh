#!/usr/bin/env bash
# Build the C99 certificates of this paper (Polya for confocal elliptic annuli) at -O0 and -O2
# with the pinned floating point flags, check that no fused multiply add instruction was emitted,
# run them at both levels and require bit-identical output, then compare the output byte for byte
# with the archived record in code/data/.
#
# Usage:  code/build_certs.sh <out_dir> [--quick | --obstruction | --box | --thin | --all]
#   <out_dir>      scratch directory for binaries and outputs (created; never inside code/).
#   --obstruction  the WPP obstruction, averaged WPP radial tail and sharp radial turning tail
#                  certificates (pass10, pass11, pass12), no arguments. Minutes.
#   --box          the two-dimensional box: the finite window k = 0..64 (pass15) and the Langer
#                  tail over the box (pass14). Minutes.
#   --thin         the thin limit at fixed mu1 on [0.5, 0.6] (pass18). About ten minutes.
#   --quick        (default) --obstruction and --box together.
#   --all          --obstruction, --box and --thin together.
# The O0 and O2 runs of one certificate run in parallel.
#
# Flags: gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -Wall
#        -Wno-unused-function -O0|-O2 X.c -lm
# Exit 0 only if every build succeeds, every vfmadd/vfmsub/vfnmadd count (objdump -d) is 0,
# every run exits 0, every -O0 stdout equals its -O2 stdout (sha256) and every archived record
# matches (cmp).
#
# Signed-by: mik-tf <mik-tf@noreply.invalid>
set -euo pipefail
OUT="${1:?usage: build_certs.sh <out_dir> [--quick | --obstruction | --box | --thin | --all]}"
MODE="${2:---quick}"
DO_OBS=0; DO_BOX=0; DO_THIN=0
case "$MODE" in
  --quick) DO_OBS=1; DO_BOX=1 ;;
  --obstruction) DO_OBS=1 ;;
  --box) DO_BOX=1 ;;
  --thin) DO_THIN=1 ;;
  --all|--heavy) MODE="--all"; DO_OBS=1; DO_BOX=1; DO_THIN=1 ;;
  *) echo "unknown mode $MODE (use --quick, --obstruction, --box, --thin or --all)"; exit 2 ;;
esac
SRC="$(cd "$(dirname "$0")" && pwd)"
DATA="$SRC/data"
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd)"
CC="${CC:-gcc}"
FLAGS="-std=c99 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -Wall -Wno-unused-function"
# Each run: source|arguments|archived record in code/data/
RUNS=()
if [ "$DO_OBS" = "1" ]; then
  RUNS+=("pass10_wpp_obstruction_cert||pass10_wpp_obstruction_cert_O2.txt")
  RUNS+=("pass11_averaged_wpp_rtail_cert||pass11_averaged_wpp_rtail_cert_O2.txt")
  RUNS+=("pass12_sharp_radial_turning_rtail_cert||pass12_sharp_radial_turning_rtail_cert_O2.txt")
fi
if [ "$DO_BOX" = "1" ]; then
  RUNS+=("pass15_box_finite_window_cert|0.49995 1.50001 64 1024 0 25 1e-8 0.50005 1.49999|pass15_box_k0_64_O2.txt")
  RUNS+=("pass14_box_langer_tail_cert|0.49995 0.50005 0.99994 1.00006|pass15_box_tail_O2.txt")
fi
if [ "$DO_THIN" = "1" ]; then
  RUNS+=("pass18_thin_limit_fixed_mu1_cert|0.5 0.6|pass18_goal1_mu1_050_060_O0.txt")
fi
fail=0
cd "$OUT"
"$CC" --version | head -1
SRCS=$(for r in "${RUNS[@]}"; do echo "${r%%|*}"; done | sort -u)
for s in $SRCS; do
  for O in O0 O2; do
    "$CC" $FLAGS -$O "$SRC/$s.c" -o "$OUT/$s.$O" -lm
    n=$(objdump -d "$OUT/$s.$O" | grep -cE 'vf(n)?m(add|sub)' || true)
    echo "build $s -$O fma_count=$n"
    [ "$n" = "0" ] || fail=1
  done
done
mkdir -p run_O0 run_O2
for r in "${RUNS[@]}"; do
  s="${r%%|*}"; rest="${r#*|}"; a="${rest%%|*}"; rec="${rest#*|}"
  tag="$s$(echo " $a" | tr ' ./-' '____')"
  ( "./$s.O0" $a > "run_O0/$tag.out" 2> "run_O0/$tag.err" ) & p0=$!
  ( "./$s.O2" $a > "run_O2/$tag.out" 2> "run_O2/$tag.err" ) & p2=$!
  wait "$p0" || { echo "run $tag -O0 FAILED"; fail=1; }
  wait "$p2" || { echo "run $tag -O2 FAILED"; fail=1; }
  h0=$(sha256sum < "run_O0/$tag.out" | cut -d' ' -f1)
  h2=$(sha256sum < "run_O2/$tag.out" | cut -d' ' -f1)
  if [ "$h0" = "$h2" ]; then
    echo "run $tag O0==O2 stdout sha256 identical $h2 ($(wc -c < "run_O2/$tag.out") bytes)"
  else
    echo "run $tag O0 and O2 stdout sha256 DIFFER ($h0 vs $h2)"; fail=1
  fi
  if grep -qE 'GIVE UP|ERROR' "run_O2/$tag.out"; then echo "run $tag output contains GIVE UP or ERROR"; fail=1; fi
  if cmp -s "run_O2/$tag.out" "$DATA/$rec"; then
    echo "archived $tag stdout == data/$rec"
  else
    echo "archived $tag stdout != data/$rec"; fail=1
  fi
done
[ "$fail" = "0" ] && echo "BUILD_CERTS ($MODE): ALL PASS" || echo "BUILD_CERTS ($MODE): FAIL"
exit "$fail"

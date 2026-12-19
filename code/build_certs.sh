#!/usr/bin/env bash
# Build the zero-libm C99 interval certificates of this paper (Polya on confocal elliptic annuli)
# at -O0 and -O2 with strict IEEE-754 hardware directed rounding (MT-401), verify zero libm.so.6
# linkage (readelf -d) and zero fused multiply-add instructions (objdump -d, FMA=0), run them at
# both levels and require bit-identical stdout (-O0 == -O2), then compare byte for byte with the
# archived records in code/data/.
#
# Usage:  code/build_certs.sh <out_dir> [--quick | --base | --obstruction | --box | --thin | --all]
#   <out_dir>      scratch directory for binaries and outputs (created; never inside code/).
#   --base         base constant certifiers (pass3, pass5 [0,16], pass6, pass7).
#   --obstruction  W'' obstruction, averaged W'' and sharp Langer tail (pass10, pass11, pass12).
#   --box          two-dimensional box: Langer tail (pass14), finite window k=0..64 cross-check
#                  (pass15) and all 6 finite-window segments k=0..276 (pass16).
#   --thin         thin limit at fixed mu1 on [0.5, 0.6] (pass18).
#   --quick        (default) --base, --obstruction and --box together.
#   --all          --base, --obstruction, --box and --thin together.
#
# Flags (MT-401, zero-libm, FMA=0):
#   gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin
#       -Wall -Wno-unused-function -O0|-O2 X.c -o X.O0|O2   (NO -lm)
#
# Signed-by: mik-tf <mik-tf@noreply.invalid>
set -euo pipefail
OUT="${1:?usage: build_certs.sh <out_dir> [--quick | --base | --obstruction | --box | --thin | --all]}"
MODE="${2:---quick}"
DO_BASE=0; DO_OBS=0; DO_BOX=0; DO_THIN=0
case "$MODE" in
  --quick) DO_BASE=1; DO_OBS=1; DO_BOX=1 ;;
  --base) DO_BASE=1 ;;
  --obstruction) DO_OBS=1 ;;
  --box) DO_BOX=1 ;;
  --thin) DO_THIN=1 ;;
  --all|--heavy) MODE="--all"; DO_BASE=1; DO_OBS=1; DO_BOX=1; DO_THIN=1 ;;
  *) echo "unknown mode $MODE (use --quick, --base, --obstruction, --box, --thin or --all)"; exit 2 ;;
esac
SRC="$(cd "$(dirname "$0")" && pwd)"
DATA="$SRC/data"
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd)"
CC="${CC:-gcc}"
FLAGS="-std=c99 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin -Wall -Wno-unused-function"

# Each run: source|arguments|archived record in code/data/
RUNS=()
if [ "$DO_BASE" = "1" ]; then
  RUNS+=("pass3_thin_ring_cert||v2_base_pass3_O2.txt")
  RUNS+=("pass5_all_q_lemma_b_cert|16 1.05 0.0009765625 0|v2_base_pass5_0_16_O2.txt")
  RUNS+=("pass6_mathieu_large_q_olver_cert||v2_base_pass6_O2.txt")
  RUNS+=("pass7_radial_lemma_b_cert||v2_base_pass7_O2.txt")
fi
if [ "$DO_OBS" = "1" ]; then
  RUNS+=("pass10_wpp_obstruction_cert||pass10_wpp_obstruction_cert_O2.txt")
  RUNS+=("pass11_averaged_wpp_rtail_cert||pass11_averaged_wpp_rtail_cert_O2.txt")
  RUNS+=("pass12_sharp_radial_turning_rtail_cert||pass12_sharp_radial_turning_rtail_cert_O2.txt")
fi
if [ "$DO_BOX" = "1" ]; then
  RUNS+=("pass14_box_langer_tail_cert|0.49995 0.50005 0.99994 1.00006|pass15_box_tail_O2.txt")
  RUNS+=("pass15_box_finite_window_cert|0.49995 1.50001 64 1024 0 25 1e-8 0.50005 1.49999|v2_box2d_pass15_k0_64_O2.txt")
  RUNS+=("pass16_finite_window_cert|0.49995 1.50001 64 1024 0 25 1e-8 0.50005 1.49999|pass15_box_k0_64_O2.txt")
  RUNS+=("pass16_finite_window_cert|0.49995 1.50001 150 1024 64 25 1e-8 0.50005 1.49999|pass15_box_k64_150_O2.txt")
  RUNS+=("pass16_finite_window_cert|0.49995 1.50001 200 1024 150 25 1e-8 0.50005 1.49999|pass15_box_k150_200_O2.txt")
  RUNS+=("pass16_finite_window_cert|0.49995 1.50001 240 1024 200 25 1e-8 0.50005 1.49999|pass15_box_k200_240_O2.txt")
  RUNS+=("pass16_finite_window_cert|0.49995 1.50001 274 1024 240 25 1e-8 0.50005 1.49999|pass15_box_k240_274_O2.txt")
  RUNS+=("pass16_finite_window_cert|0.49995 1.50001 276 1024 274 25 1e-8 0.50005 1.49999|pass15_box_k274_276_O2.txt")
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
    "$CC" $FLAGS -$O "$SRC/$s.c" -o "$OUT/$s.$O"
    libm=$(readelf -d "$OUT/$s.$O" | grep -c 'libm\.so' || true)
    n=$(objdump -d "$OUT/$s.$O" | grep -cE 'vf(n)?m(add|sub)' || true)
    echo "build $s -$O libm=$libm FMA=$n"
    [ "$libm" = "0" ] || fail=1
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
    echo "run $tag -O0 == -O2 stdout sha256 identical $h2 ($(wc -c < "run_O2/$tag.out") bytes)"
  else
    echo "run $tag stdout sha256 mismatch between O0 and O2 ($h0 vs $h2)"; fail=1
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

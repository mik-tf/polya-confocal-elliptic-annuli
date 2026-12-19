/-
  PolyaConfocal/Stitch.lean

  Combinatorial stitching of the Pass 17 to 19 certificate ledger, checked
  by the kernel with `decide` on natural numbers (no native code).

  Thickness h is recorded in units of 1e-9. The five pieces are
    (0, 0.0305]           Pass 18 zero-libm thin limit
    [0.03025, 0.25]       Pass 17 zero-libm march
    [0.25, 0.625]         Pass 18 zero-libm march with 0.025 tail boxes
    [0.625, 0.75]         Pass 19 zero-libm march
    [0.75, 1.0]           Pass 19 zero-libm march with 0.00625 tail boxes
  and we check that they chain from 0 to 1.0 with no gap.

  These are statements about the recorded ledger (the numbers the C
  zero-libm certifiers printed). They do not re-run the interval arithmetic.
-/
import PolyaConfocal.OrderedField

namespace PolyaConfocal

namespace Stitch

/-- Reach of a chain of closed intervals starting at `c`: each interval must
    start at or below the current reach; the reach is then extended. A gap
    sends the reach to 0. -/
def chainReach : Nat → List (Nat × Nat) → Nat
  | c, [] => c
  | c, (lo, hi) :: rest => if lo ≤ c then chainReach (max c hi) rest else 0

/-- The five h pieces, units of 1e-9. -/
def hPieces : List (Nat × Nat) :=
  [(0, 30500000), (30250000, 250000000), (250000000, 625000000),
   (625000000, 750000000), (750000000, 1000000000)]

theorem hPieces_cover : chainReach 0 hPieces = 1000000000 := by decide

/-- The thin limit piece and the Pass 17 march overlap on [0.03025, 0.0305]. -/
theorem thin_march_overlap : 30250000 < 30500000 := by decide

/-- Pass 19 tail boxes on [0.75, 1.0]: 40 boxes of width 0.00625. -/
def tailBoxes075 : List (Nat × Nat) :=
  (List.range 40).map (fun i => (750000000 + 6250000 * i, 750000000 + 6250000 * (i + 1)))

theorem tailBoxes075_cover : chainReach 750000000 tailBoxes075 = 1000000000 := by decide

/-- The 40 tail thresholds K* reported by the Pass 14 certifier on those boxes. -/
def kStar075 : List Nat :=
  [171, 172, 175, 176, 178, 180, 182, 185, 187, 189, 191, 194, 196, 199, 202, 204,
   207, 210, 212, 215, 218, 221, 225, 228, 231, 233, 236, 240, 243, 247, 251, 254,
   258, 262, 266, 271, 274, 278, 284, 288]

theorem kStar075_length : kStar075.length = 40 := by decide
theorem kStar075_bounds : kStar075.all (fun k => 171 ≤ k && k ≤ 288) = true := by decide

/-- Pass 19 tail boxes on [0.625, 0.75]: 5 boxes of width 0.025. -/
def tailBoxes0625 : List (Nat × Nat) :=
  (List.range 5).map (fun i => (625000000 + 25000000 * i, 625000000 + 25000000 * (i + 1)))

theorem tailBoxes0625_cover : chainReach 625000000 tailBoxes0625 = 750000000 := by decide

def kStar0625 : List Nat := [299, 316, 336, 358, 383]
theorem kStar0625_length : kStar0625.length = 5 := by decide

/-- Pass 18 tail boxes on [0.25, 1.0]: 30 boxes of width 0.025; the first 15
    serve [0.25, 0.625]. -/
def tailBoxes025 : List (Nat × Nat) :=
  (List.range 15).map (fun i => (250000000 + 25000000 * i, 250000000 + 25000000 * (i + 1)))

theorem tailBoxes025_cover : chainReach 250000000 tailBoxes025 = 625000000 := by decide

/-- Piece count and identity counts reported for Pass 17 to 19 (203 pieces;
    Pass 19: 153 of 153 and 208 of 208 runs identical at -O0 and -O2). -/
theorem pass19_piece_count : 79 + 124 = 203 ∧ 79 + 74 = 153 ∧ 124 + 84 = 208 := by decide

/-- Reported minimal margins in units of 1e-6 are positive: global finite
    slack 0.000038 at k = 82.917694 and tail margin 0.002794 at K* = 172. -/
theorem pass19_margins_pos : 0 < 38 ∧ 0 < 2794 := by decide

/-! ### Theorem 2 box, units of 1e-6 -/

def mu1Lo : Nat := 499950
def mu1Hi : Nat := 500050
def mu2Lo : Nat := 1499990
def mu2Hi : Nat := 1500010

theorem box2d_contains_center :
    mu1Lo ≤ 500000 ∧ 500000 ≤ mu1Hi ∧ mu2Lo ≤ 1500000 ∧ 1500000 ≤ mu2Hi := by decide

/-- The induced thickness box is [0.99994, 1.00006]. -/
theorem box2d_h_range : mu2Lo - mu1Hi = 999940 ∧ mu2Hi - mu1Lo = 1000060 := by decide

/-- k segments of the Theorem 2 finite window. -/
def box2dSegs : List (Nat × Nat) :=
  [(0, 64), (64, 150), (150, 200), (200, 240), (240, 274), (274, 276)]

theorem box2d_segs_cover : chainReach 0 box2dSegs = 276 := by decide

/-- The window reaches past the tail threshold K* = 275. -/
theorem box2d_window_meets_tail : 275 ≤ chainReach 0 box2dSegs := by decide

/-- Minimal slacks per segment, units of 1e-6, are all positive. -/
def box2dSlacks : List Nat := [539365, 518780, 92295586, 144163530, 185364364, 218836078]

theorem box2d_slacks_pos : box2dSlacks.all (fun s => 0 < s) = true := by decide

/-- Tail margin arithmetic at k = K* = 275 with c' = 0.358888,
    R1 = 1.707208, R0 = 33.527397 (units of 1e-6), using
    275^(1/3) <= 6.51 (since 6.51^3 >= 275):
    R1 * 6.51 + R0 < c' * 275. -/
theorem box2d_cuberoot_bound : 275 * 1000000 ≤ 651 * 651 * 651 := by decide

theorem box2d_tail_margin : 1707208 * 651 + 33527397 * 100 < 358888 * 275 * 100 := by decide

end Stitch

end PolyaConfocal

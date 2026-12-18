/-
  PolyaConfocal/Geometry.lean

  Confocal elliptic annulus Omega(mu1, mu2) = { mu1 < mu < mu2 } in elliptic
  coordinates x = cosh mu cos nu, y = sinh mu sin nu (focal half distance 1).

  The model carries an abstract increasing function `sh` standing for
  t |-> sinh (2 t), the constant `halfPi` = pi / 2 and `inv4Pi` = 1 / (4 pi).
  The area functional is the closed form
      |Omega(mu1, mu2)| = (pi / 2) (sinh 2 mu2 - sinh 2 mu1),
  and the Weyl term is W(k) = |Omega| k^2 / (4 pi) = k^2 S / 8.
  The analytic evaluation of the area integral is in the paper; here we prove
  the algebraic step of that evaluation, additivity, positivity and the
  monotonicity facts the assembly uses.
-/
import PolyaConfocal.OrderedField

namespace PolyaConfocal

section Geometry

variable {R : Type} [OrderedField R]

/-- Abstract data of the confocal family: `sh` models t |-> sinh (2 t). -/
structure ConfocalModel (R : Type) [OrderedField R] where
  sh : R → R
  sh_mono : ∀ {a b : R}, a ≤ b → sh a ≤ sh b
  halfPi : R
  halfPi_pos : (0 : R) < halfPi
  inv4Pi : R
  inv4Pi_pos : (0 : R) < inv4Pi

variable (M : ConfocalModel R)

/-- S(mu1, mu2) = sinh 2 mu2 - sinh 2 mu1. -/
def sgap (a b : R) : R := M.sh b - M.sh a

/-- Area of the confocal annulus: (pi / 2) S(mu1, mu2). -/
def area (a b : R) : R := M.halfPi * sgap M a b

/-- Two-dimensional Weyl term |Omega| k^2 / (4 pi). -/
def weyl (k a b : R) : R := area M a b * (k * k) * M.inv4Pi

theorem neg_le_neg' {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h2 := OrderedField.add_le_add_left a b ((-a) + (-b)) h
  have e1 : (-a + -b) + a = -b := by
    rw [OrderedField.add_comm (-a) (-b), OrderedField.add_assoc,
      OrderedField.add_left_neg, add_zero]
  have e2 : (-a + -b) + b = -a := by
    rw [OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]
  rw [e1, e2] at h2
  exact h2

theorem neg_zero' : -(0 : R) = 0 := by
  have h := OrderedField.add_left_neg (0 : R)
  rw [add_zero] at h
  exact h

theorem sub_add_sub_cancel' (a b c : R) : (b - a) + (c - b) = c - a := by
  show (b + -a) + (c + -b) = c + -a
  rw [OrderedField.add_comm b (-a), OrderedField.add_assoc, add_left_comm b c (-b),
      add_right_neg, add_zero, OrderedField.add_comm]

/-- Algebraic step of the area integral: integrating sinh^2 mu + sin^2 nu over
    nu in [0, 2 pi] gives 2 pi s + pi = pi (1 + 2 s) = pi cosh 2 mu, with
    s = sinh^2 mu and cosh 2 mu = 1 + 2 sinh^2 mu. -/
theorem nu_integral_identity (p s : R) : (p + p) * s + p = p * (1 + (s + s)) := by
  rw [right_distrib, OrderedField.left_distrib, mul_one, OrderedField.left_distrib]
  exact OrderedField.add_comm _ _

/-- S is antitone in mu1 and monotone in mu2. -/
theorem sgap_mono {a b c d : R} (ha : a ≤ b) (hc : c ≤ d) : sgap M b c ≤ sgap M a d :=
  add_le_add (M.sh_mono hc) (neg_le_neg' (M.sh_mono ha))

theorem sgap_nonneg {a b : R} (h : a ≤ b) : (0 : R) ≤ sgap M a b :=
  sub_nonneg_of_le (M.sh_mono h)

/-- Area additivity: |Omega(a, b)| + |Omega(b, c)| = |Omega(a, c)|. -/
theorem area_additive (a b c : R) : area M a b + area M b c = area M a c := by
  unfold area sgap
  rw [← OrderedField.left_distrib, sub_add_sub_cancel']

theorem area_mono {a b c d : R} (ha : a ≤ b) (hc : c ≤ d) : area M b c ≤ area M a d :=
  mul_le_mul_of_nonneg_left (sgap_mono M ha hc) (le_of_lt M.halfPi_pos)

theorem area_nonneg {a b : R} (h : a ≤ b) : (0 : R) ≤ area M a b :=
  OrderedField.mul_nonneg (le_of_lt M.halfPi_pos) (sgap_nonneg M h)

/-- Strict positivity of the area for a strictly increasing `sh`. -/
theorem area_pos (hs : ∀ {x y : R}, x < y → M.sh x < M.sh y) {a b : R} (h : a < b) :
    (0 : R) < area M a b :=
  mul_pos M.halfPi_pos (sub_pos_of_lt (hs h))

/-- The Weyl term is monotone under enlarging the annulus, for every k. -/
theorem weyl_mono (k : R) {a b c d : R} (ha : a ≤ b) (hc : c ≤ d) :
    weyl M k b c ≤ weyl M k a d := by
  unfold weyl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (area_mono M ha hc) (sq_nonneg k)) (le_of_lt M.inv4Pi_pos)

theorem weyl_nonneg (k : R) {a b : R} (h : a ≤ b) : (0 : R) ≤ weyl M k a b :=
  OrderedField.mul_nonneg (OrderedField.mul_nonneg (area_nonneg M h) (sq_nonneg k))
    (le_of_lt M.inv4Pi_pos)

/-- Weyl term in the form (k^2 S) times (pi / 2)(1 / (4 pi)) = k^2 S / 8. -/
theorem weyl_eq (k a b : R) :
    weyl M k a b = (k * k * sgap M a b) * (M.halfPi * M.inv4Pi) := by
  unfold weyl area
  rw [OrderedField.mul_comm M.halfPi (sgap M a b),
      OrderedField.mul_assoc (sgap M a b) M.halfPi (k * k),
      OrderedField.mul_comm M.halfPi (k * k),
      ← OrderedField.mul_assoc (sgap M a b) (k * k) M.halfPi,
      OrderedField.mul_assoc (sgap M a b * (k * k)) M.halfPi M.inv4Pi,
      OrderedField.mul_comm (sgap M a b) (k * k)]

end Geometry

end PolyaConfocal

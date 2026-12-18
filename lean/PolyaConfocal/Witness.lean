/-
  PolyaConfocal/Witness.lean

  Type level consistency only: the certificate structures are inhabited
  over the exact rationals by a degenerate model (sh = 0, N = 0). This shows
  the hypothesis bundles are not contradictory as types. It says nothing
  about Mathieu eigenvalues; the numerical content lives in the C99
  certificates documented in the paper.
-/
import PolyaConfocal.MasterAssembly

namespace PolyaConfocal

section Witness

variable {R : Type} [OrderedField R]

def trivialConfocal (R : Type) [OrderedField R] : ConfocalModel R where
  sh := fun _ => 0
  sh_mono := fun _ => OrderedField.le_refl _
  halfPi := 1
  halfPi_pos := zero_lt_one
  inv4Pi := 1
  inv4Pi_pos := zero_lt_one

def trivialSpectral (R : Type) [OrderedField R] : SpectralModel R where
  toConfocalModel := trivialConfocal R
  N := fun _ _ _ => 0
  N_domain_mono := fun _ _ => OrderedField.le_refl _
  N_k_mono := fun _ => OrderedField.le_refl _

theorem trivial_weyl_zero (k a b : R) : weyl (trivialConfocal R) k a b = 0 := by
  show (1 * ((0 : R) - 0)) * (k * k) * 1 = 0
  rw [sub_eq_add_neg, neg_zero', add_zero, mul_zero, zero_mul, mul_one]

theorem trivial_weyl_nonneg (k a b : R) : (0 : R) ≤ weyl (trivialConfocal R) k a b := by
  rw [trivial_weyl_zero]
  exact OrderedField.le_refl _

theorem trivial_polya (k a b : R) : PolyaAt (trivialSpectral R) k a b := by
  show (0 : R) ≤ weyl (trivialConfocal R) k a b
  rw [trivial_weyl_zero]
  exact OrderedField.le_refl _

def trivialFixedMu1 (R : Type) [OrderedField R] : FixedMu1Certificates R where
  S := trivialSpectral R
  m0 := 0
  delta := 1
  thin := fun _ _ _ => trivial_polya _ _ _
  nLeaf := 0
  bp := fun _ => 1
  bp0 := OrderedField.le_refl _
  bpTop := OrderedField.le_refl _
  K := fun _ => 0
  leafWindow := fun _ _ _ => trivial_weyl_nonneg _ _ _
  leafTail := fun _ _ _ _ => trivial_polya _ _ _

def trivialBox2D (R : Type) [OrderedField R] : Box2DCertificates R where
  S := trivialSpectral R
  a := 0
  b := 0
  c := 0
  d := 0
  nSeg := 0
  kb := fun _ => 0
  kb0 := OrderedField.le_refl _
  Kstar := 0
  kbTop := OrderedField.le_refl _
  seg := fun _ _ _ => trivial_weyl_nonneg _ _ _
  tail := fun _ _ _ _ _ => trivial_polya _ _ _

end Witness

/-- The interfaces are inhabited over the exact rationals. -/
theorem witness_fixed_mu1_Q : Nonempty (FixedMu1Certificates ExactRat.Q) :=
  ⟨trivialFixedMu1 ExactRat.Q⟩

theorem witness_box2d_Q : Nonempty (Box2DCertificates ExactRat.Q) :=
  ⟨trivialBox2D ExactRat.Q⟩

end PolyaConfocal

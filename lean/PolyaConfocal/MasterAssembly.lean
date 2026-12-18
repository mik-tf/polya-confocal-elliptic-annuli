/-
  PolyaConfocal/MasterAssembly.lean

  The assembly theorems. Every numerical certificate enters as an explicit
  hypothesis (a field of a certificate structure); Lean checks only that the
  certificates, together with domain monotonicity and the area formula,
  imply the Polya inequality on the stated parameter set.

  Theorem A (fixed mu1 = m0, every h in (0, 1], every k >= 0):
    thin limit on (0, delta], then a chain of h leaves [bp i, bp (i+1)]
    reaching 1, each with a finite k window up to K i and a Langer tail
    for k >= K i.

  Theorem B (two dimensional box): a k segment chain of window
  certificates N(k; a, d) <= W(k; b, c) up to Kstar, and a tail certificate
  for k >= Kstar, give Polya on the whole box [a, b] x [c, d].
-/
import PolyaConfocal.Spectral

namespace PolyaConfocal

section Assembly

variable {R : Type} [OrderedField R]

theorem chain_cover (b : Nat → R) (g : R) :
    ∀ n : Nat, b 0 ≤ g → g ≤ b (n + 1) → ∃ i, i ≤ n ∧ b i ≤ g ∧ g ≤ b (i + 1) := by
  intro n
  induction n with
  | zero => intro h0 h1; exact ⟨0, Nat.le_refl 0, h0, h1⟩
  | succ n ih =>
    intro h0 h1
    rcases OrderedField.le_total g (b (n + 1)) with hle | hge
    · rcases ih h0 hle with ⟨i, hi, hlo, hhi⟩
      exact ⟨i, Nat.le_succ_of_le hi, hlo, hhi⟩
    · exact ⟨n + 1, Nat.le_refl _, hge, h1⟩

/-- Certificate interface for the fixed inner boundary sweep (Pass 17 to 19). -/
structure FixedMu1Certificates (R : Type) [OrderedField R] where
  S : SpectralModel R
  m0 : R
  delta : R
  /-- Pass 18 thin limit theorem: 0 < h <= delta. -/
  thin : ∀ {h k : R}, 0 < h → h ≤ delta → 0 ≤ k → PolyaAt S k m0 (m0 + h)
  nLeaf : Nat
  bp : Nat → R
  bp0 : bp 0 ≤ delta
  bpTop : 1 ≤ bp (nLeaf + 1)
  K : Nat → R
  /-- Finite window on leaf i (count on the thick end, Weyl on the thin end). -/
  leafWindow : ∀ {i : Nat} {k : R}, i ≤ nLeaf → 0 ≤ k → k ≤ K i →
    S.N k m0 (m0 + bp (i + 1)) ≤ weyl S.toConfocalModel k m0 (m0 + bp i)
  /-- Langer / Olver tail on leaf i (Pass 14 box certificate). -/
  leafTail : ∀ {i : Nat} {h k : R}, i ≤ nLeaf → bp i ≤ h → h ≤ bp (i + 1) →
    K i ≤ k → PolyaAt S k m0 (m0 + h)

/-- Theorem A: Polya for Omega(m0, m0 + h), every h in (0, 1], every k >= 0. -/
theorem fixed_mu1_master (C : FixedMu1Certificates R) :
    ∀ {h : R}, 0 < h → h ≤ 1 → ∀ {k : R}, 0 ≤ k → PolyaAt C.S k C.m0 (C.m0 + h) := by
  intro h hpos h1 k hk
  rcases OrderedField.le_total h C.delta with hd | hd
  · exact C.thin hpos hd hk
  · have hb0 : C.bp 0 ≤ h := OrderedField.le_trans C.bp0 hd
    have hbt : h ≤ C.bp (C.nLeaf + 1) := OrderedField.le_trans h1 C.bpTop
    rcases chain_cover C.bp h C.nLeaf hb0 hbt with ⟨i, hi, hlo, hhi⟩
    rcases OrderedField.le_total k (C.K i) with hkK | hkK
    · exact h_window C.S hlo hhi (C.leafWindow hi hk hkK)
    · exact C.leafTail hi hlo hhi hkK

/-- Certificate interface for a two dimensional (mu1, mu2) box (Pass 15). -/
structure Box2DCertificates (R : Type) [OrderedField R] where
  S : SpectralModel R
  a : R
  b : R
  c : R
  d : R
  nSeg : Nat
  kb : Nat → R
  kb0 : kb 0 ≤ 0
  Kstar : R
  kbTop : Kstar ≤ kb (nSeg + 1)
  /-- Window certificate on each k segment. -/
  seg : ∀ {j : Nat} {k : R}, j ≤ nSeg → kb j ≤ k → k ≤ kb (j + 1) →
    S.N k a d ≤ weyl S.toConfocalModel k b c
  /-- Tail certificate on the box for k >= Kstar. -/
  tail : ∀ {mu1 mu2 k : R}, a ≤ mu1 → mu1 ≤ b → c ≤ mu2 → mu2 ≤ d → Kstar ≤ k →
    PolyaAt S k mu1 mu2

/-- Theorem B: Polya on every annulus of the box, for every k >= 0. -/
theorem box2d_master (B : Box2DCertificates R) :
    ∀ {mu1 mu2 : R}, B.a ≤ mu1 → mu1 ≤ B.b → B.c ≤ mu2 → mu2 ≤ B.d →
      ∀ {k : R}, 0 ≤ k → PolyaAt B.S k mu1 mu2 := by
  intro mu1 mu2 ha hb hc hd k hk
  rcases OrderedField.le_total k B.Kstar with hkK | hkK
  · have h0 : B.kb 0 ≤ k := OrderedField.le_trans B.kb0 hk
    have ht : k ≤ B.kb (B.nSeg + 1) := OrderedField.le_trans hkK B.kbTop
    rcases chain_cover B.kb k B.nSeg h0 ht with ⟨j, hj, hlo, hhi⟩
    exact box_lemma B.S ha hb hc hd (B.seg hj hlo hhi)
  · exact B.tail ha hb hc hd hkK

/-- Thin limit two regime split (Pass 18): Theorem W for k <= k0, Theorem W''
    for k >= k0, give the thin limit statement for all k >= 0. -/
theorem thin_two_regime (S : SpectralModel R) {m0 delta k0 : R}
    (hW : ∀ {h k : R}, 0 < h → h ≤ delta → 0 ≤ k → k ≤ k0 → PolyaAt S k m0 (m0 + h))
    (hW2 : ∀ {h k : R}, 0 < h → h ≤ delta → k0 ≤ k → PolyaAt S k m0 (m0 + h)) :
    ∀ {h k : R}, 0 < h → h ≤ delta → 0 ≤ k → PolyaAt S k m0 (m0 + h) := by
  intro h k hp hd hk
  rcases OrderedField.le_total k k0 with h' | h'
  · exact hW hp hd hk h'
  · exact hW2 hp hd h'

end Assembly

end PolyaConfocal

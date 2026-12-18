/-
  PolyaConfocal/Spectral.lean

  Dirichlet counting on confocal annuli, as an explicit interface.
  N k mu1 mu2 is the number of Dirichlet eigenvalues lambda <= k^2 of
  Omega(mu1, mu2). Two classical facts are fields of the interface:
    * domain monotonicity (Dirichlet min-max: a larger annulus has at least
      as many eigenvalues below k^2);
    * monotonicity in k.
  The Mathieu separation writes N as a finite sum over angular branches
  (even ce_m and odd se_m); we prove that such a sum inherits monotonicity
  in k from its branches.

  The box lemma is the transfer rule behind every finite window certificate:
  a count on the larger annulus Omega(a, d) against the Weyl term of the
  smaller annulus Omega(b, c) closes the Polya inequality for every annulus
  Omega(mu1, mu2) with a <= mu1 <= b and c <= mu2 <= d.
-/
import PolyaConfocal.Geometry

namespace PolyaConfocal

section Spectral

variable {R : Type} [OrderedField R]

/-- Dirichlet counting interface on the confocal family. -/
structure SpectralModel (R : Type) [OrderedField R] extends ConfocalModel R where
  N : R → R → R → R
  N_domain_mono : ∀ {k a a' b b' : R}, a' ≤ a → b ≤ b' → N k a b ≤ N k a' b'
  N_k_mono : ∀ {k k' a b : R}, k ≤ k' → N k a b ≤ N k' a b

variable (S : SpectralModel R)

/-- The Polya inequality N(k^2) <= |Omega| k^2 / (4 pi) at one k. -/
def PolyaAt (k a b : R) : Prop := S.N k a b ≤ weyl S.toConfocalModel k a b

/-- Finite sum of branch counts: sum over m < n of f m. -/
def finSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => finSum f n + f n

theorem finSum_mono (f g : Nat → R) (h : ∀ m, f m ≤ g m) : ∀ n, finSum f n ≤ finSum g n := by
  intro n
  induction n with
  | zero => exact OrderedField.le_refl _
  | succ n ih => exact add_le_add ih (h n)

/-- Mathieu counting monotonicity: if each angular branch count (even and odd
    families) is monotone in k, so is the separated total count. -/
theorem mathieu_count_mono (ce se : Nat → R → R)
    (hce : ∀ m {k k' : R}, k ≤ k' → ce m k ≤ ce m k')
    (hse : ∀ m {k k' : R}, k ≤ k' → se m k ≤ se m k')
    (n : Nat) {k k' : R} (hk : k ≤ k') :
    finSum (fun m => ce m k) n + finSum (fun m => se m k) n ≤
      finSum (fun m => ce m k') n + finSum (fun m => se m k') n :=
  add_le_add (finSum_mono _ _ (fun m => hce m hk) n) (finSum_mono _ _ (fun m => hse m hk) n)

/-- Box lemma: a window certificate N(k; a, d) <= W(k; b, c) closes Polya for
    every confocal annulus between the inner box [a, b] and outer box [c, d]. -/
theorem box_lemma {k a b c d mu1 mu2 : R}
    (ha : a ≤ mu1) (hb : mu1 ≤ b) (hc : c ≤ mu2) (hd : mu2 ≤ d)
    (hcert : S.N k a d ≤ weyl S.toConfocalModel k b c) : PolyaAt S k mu1 mu2 :=
  OrderedField.le_trans (S.N_domain_mono ha hd)
    (OrderedField.le_trans hcert (weyl_mono S.toConfocalModel k hb hc))

/-- A window certificate on a box transfers to every sub-box (this is how
    certificates on a parent h box feed the leaves after halving). -/
theorem window_shrink {k a b c d a' b' c' d' : R}
    (ha : a ≤ a') (hb : b' ≤ b) (hc : c ≤ c') (hd : d' ≤ d)
    (hcert : S.N k a d ≤ weyl S.toConfocalModel k b c) :
    S.N k a' d' ≤ weyl S.toConfocalModel k b' c' :=
  OrderedField.le_trans (S.N_domain_mono ha hd)
    (OrderedField.le_trans hcert (weyl_mono S.toConfocalModel k hb hc))

/-- Fixed inner boundary m0 and thickness box [hl, hh]: the window
    N(k; m0, m0 + hh) <= W(k; m0, m0 + hl) closes every h in [hl, hh]. -/
theorem h_window {k m0 hl hh h : R} (hlo : hl ≤ h) (hhi : h ≤ hh)
    (hcert : S.N k m0 (m0 + hh) ≤ weyl S.toConfocalModel k m0 (m0 + hl)) :
    PolyaAt S k m0 (m0 + h) :=
  box_lemma S (OrderedField.le_refl m0) (OrderedField.le_refl m0)
    (OrderedField.add_le_add_left _ _ m0 hlo) (OrderedField.add_le_add_left _ _ m0 hhi) hcert

end Spectral

end PolyaConfocal

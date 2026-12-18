/-
  PolyaConfocal: Lean 4 assembly for Dirichlet Polya on confocal elliptic
  annuli. Pure Lean core, no Mathlib. Numerical certificates are explicit
  hypotheses; see the paper for the C99 audit trail.
-/
import PolyaConfocal.OrderedField
import PolyaConfocal.Geometry
import PolyaConfocal.Spectral
import PolyaConfocal.Stitch
import PolyaConfocal.MasterAssembly
import PolyaConfocal.Witness

#print axioms PolyaConfocal.area_mono
#print axioms PolyaConfocal.weyl_mono
#print axioms PolyaConfocal.nu_integral_identity
#print axioms PolyaConfocal.mathieu_count_mono
#print axioms PolyaConfocal.box_lemma
#print axioms PolyaConfocal.fixed_mu1_master
#print axioms PolyaConfocal.box2d_master
#print axioms PolyaConfocal.thin_two_regime
#print axioms PolyaConfocal.Stitch.hPieces_cover
#print axioms PolyaConfocal.Stitch.tailBoxes075_cover
#print axioms PolyaConfocal.Stitch.box2d_segs_cover
#print axioms PolyaConfocal.Stitch.box2d_tail_margin
#print axioms PolyaConfocal.witness_fixed_mu1_Q
#print axioms PolyaConfocal.witness_box2d_Q

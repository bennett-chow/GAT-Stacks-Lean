import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # Ambient partial diffeomorphisms from diffeomorphisms of open subsets -/
noncomputable section
open Set Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Diffeomorph
variable {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {U : Opens M} {V : Opens N}

/-- View a diffeomorphism between actual open subsets as an ambient partial
 diffeomorphism, with those exact source and target sets. -/
def toAmbientPartialDiffeomorph (Φ : U ≃ₘ⟮I,J⟯ V) (hU : Nonempty U) :
    PartialDiffeomorph I J M N ∞ :=
  ((DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal U hU).symm.trans
    Φ.toPartialDiffeomorph).trans
    (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal V (hU.map Φ))

@[simp]
theorem toAmbientPartialDiffeomorph_source (Φ : U ≃ₘ⟮I,J⟯ V) (hU : Nonempty U) :
    (Φ.toAmbientPartialDiffeomorph hU).source = U := by
  ext x
  simp [toAmbientPartialDiffeomorph,
    DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal,
    Diffeomorph.toPartialDiffeomorph, _root_.PartialDiffeomorph.trans]

@[simp]
theorem toAmbientPartialDiffeomorph_target (Φ : U ≃ₘ⟮I,J⟯ V) (hU : Nonempty U) :
    (Φ.toAmbientPartialDiffeomorph hU).target = V := by
  ext x
  simp [toAmbientPartialDiffeomorph,
    DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal,
    Diffeomorph.toPartialDiffeomorph, _root_.PartialDiffeomorph.trans]

/-- The ambient map agrees on its actual domain with the supplied map. -/
theorem toAmbientPartialDiffeomorph_apply (Φ : U ≃ₘ⟮I,J⟯ V) (hU : Nonempty U)
    (x : U) : (Φ.toAmbientPartialDiffeomorph hU) x.val = (Φ x).val := by
  let e := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) U hU
  change (Φ (e.symm x.val)).val = (Φ x).val
  rw [show e.symm x.val = x from e.left_inv' (mem_univ x)]

/-- The inverse ambient map likewise agrees with the supplied inverse. -/
theorem toAmbientPartialDiffeomorph_symm_apply (Φ : U ≃ₘ⟮I,J⟯ V) (hU : Nonempty U)
    (y : V) : (Φ.toAmbientPartialDiffeomorph hU).symm y.val = (Φ.symm y).val := by
  let e := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := J) V (hU.map Φ)
  change (Φ.symm (e.symm y.val)).val = (Φ.symm y).val
  rw [show e.symm y.val = y from e.left_inv' (mem_univ y)]

end Diffeomorph

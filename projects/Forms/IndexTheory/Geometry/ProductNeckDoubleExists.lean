import IndexTheory.Geometry.ProductNeckDoubleInterface
import IndexTheory.Geometry.ProductNeckDoubleMetric
import IndexTheory.Geometry.ProductNeckDoubleOrientation
import IndexTheory.Geometry.ProductNeckOrientationExtend

/-!
# The double exists (D1–D4)

Every compact product-neck domain `K ⊆ M` has a closed isometric, orientation-preserving
extension with source `interior K`: the double `K ∪_∂ K` with the glued metric and orientation,
`j` the positive patch.
-/

noncomputable section

open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory

namespace NeckDouble

/-- **The double exists.** -/
theorem doubleExists : DoubleExists := by
  unfold DoubleExists
  intro M _ _ _ _ K Y _ _ _ _ _ c ε hε hsrc hK hne hside hfr g o h oY hor hiso
  let d : Domain M Y := ⟨c, ε, hε, hsrc, K, hK, hside, hfr, hne⟩
  obtain ⟨G, hG⟩ := Domain.exists_metric d g h hiso
  obtain ⟨oD, hoD⟩ := Domain.exists_orientation d o h oY (neck_orientation_extend hε hsrc h oY o hor)
  exact ⟨ClosedExtension.mk d.D G oD (d.patchPD DPatch.pos) rfl
    (fun x hx v w => hG DPatch.pos x hx v w) (fun x hx => hoD x hx _ (fun _ => rfl))⟩

end NeckDouble

end IndexTheory

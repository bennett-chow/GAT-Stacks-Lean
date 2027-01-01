/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype

/-! # Locally smooth tangent fields on an open restriction -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Local smoothness of an actual field survives restriction to any open source. -/
theorem contMDiffOn_restrictOpenTangentField
    (U : TopologicalSpace.Opens M) (X : (x : M) → TangentSpace I x)
    {O : Set M} (hX : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) O) :
    ContMDiffOn I I.tangent ∞
      (fun x : U => (⟨x, restrictOpenTangentField U X x⟩ : TangentBundle I U))
      ((Subtype.val : U → M) ⁻¹' O) := by
  apply hX.mpullback_vectorField_preimage (n := ∞)
    (contMDiff_subtype_val (I := I) (U := U))
  · intro x _
    rw [mfderiv_subtype_val (I := I) U x]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
  · simp

end DifferentialGeometry.Geometry.Curvature
end

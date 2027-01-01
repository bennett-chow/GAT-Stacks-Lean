/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.ParametricRegularity
import DifferentialGeometry.Tensor.Alternating.BundleMaps

/-! # The actual ordered differential tensor on its original relative domain

The tensor is the literal ordered wedge of spatial differentials, in the
original bundle topology. Its smoothness follows from the actual coordinate
maps on the same time set; no tensor regularity premise is supplied.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Ordered alternating product in the original cotangent topology. -/
def orderedCotangentForm (x : M) : ∀ l : ℕ,
    (Fin l → Tensor0SSpace 1 I x) → (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ :=
  Nat.rec
    (motive := fun l => (Fin l → Tensor0SSpace 1 I x) →
      (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ)
    (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace I x) (Fin 0) 1)
    (fun l rec α => ContinuousAlternatingMap.covectorWedge
      (cotangentToCLM (I := I) (α 0)) (rec (fun i : Fin l => α i.succ)))

/-- Raw covariant tensor of the original ordered spatial differentials. -/
def orderedDifferentialTensor {l : ℕ} (f : Fin l → ℝ → M → ℝ)
    (t : ℝ) (x : M) : Tensor0SSpace l I x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
    (orderedCotangentForm x l
      (fun i => differential1FormFun (I := I) (f i t) x)).toContinuousMultilinearMap

/-- Joint coordinate smoothness produces joint raw-tensor smoothness on the
same arbitrary relative time set and open spatial domain. -/
theorem contMDiffOn_orderedDifferentialTensor
    {J : Set ℝ} {U : Set M} (hU : IsOpen U) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ)
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (J ×ˢ U)) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel l ℝ E)) ∞
      (fun p : ℝ × M =>
        (⟨p.2, orderedDifferentialTensor f p.1 p.2⟩ :
          TotalSpace (Tensor0SModel l ℝ E) (fun x : M => Tensor0SSpace l I x)))
      (J ×ˢ U) := by
  have h := DifferentialGeometry.Geometry.Operator.contMDiffOn_ordered_differentialForm
    hU f hf
  have hh := h.alternating_bundle_toMultilinear
  dsimp only [orderedDifferentialTensor, orderedCotangentForm,
    tensor0SSpaceFiberContinuousLinearEquiv_symm_apply]
  convert! (postTransparency := .all) hh using 1

end RicciFlow.Geometry.Operator

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Tensor.Alternating.Section
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
import DifferentialGeometry.Tensor.RSTensor.Coordinates.Field

/-!
# Compatible smooth representations of one-forms

Rank-one covariant tensors, alternating one-forms and continuous linear
covectors represent the same geometric sections. These bridges retain
smoothness and the actual evaluations; no global frame is chosen.
-/

noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

/-- A smooth rank-one covariant tensor is a smooth field of continuous
linear covectors under the canonical evaluation map. -/
theorem cotangentToCLM_contMDiff
    (A : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (cotangentToCLM (A x))) := by
  intro x₀
  let et := trivializationAt (Tensor0SModel 1 ℝ E)
    (fun x : M => Tensor0SSpace 1 I x) x₀
  let ec := trivializationAt (E →L[ℝ] ℝ)
    (fun x : M => TangentSpace I x →L[ℝ] ℝ) x₀
  rw [Bundle.Trivialization.contMDiffAt_section_iff ec
    (mem_baseSet_trivializationAt _ _ _)]
  have ht := (Bundle.Trivialization.contMDiffAt_section_iff et
    (mem_baseSet_trivializationAt _ _ _)).mp (A.contMDiff x₀)
  let L := (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearMap
  have hc := L.contMDiff.contMDiffAt.comp x₀ ht
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [ec.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)] with x hx
  apply ContinuousLinearMap.ext
  intro v
  rw [hom_trivializationAt_apply]
  change _ = A x (fun i : Fin 1 =>
    (trivializationAt E (TangentSpace I) x₀).symmL ℝ x
      ((Fin.snoc (α := fun _ : Fin 1 => E) 0 v) i))
  simp [ContinuousLinearMap.inCoordinates, cotangentToCLM]
  rfl

/-- Converting a tensor to a covector section and then to an alternating
one-form recovers the original smooth tensor. -/
theorem toMultilinear_ofCotangent_cotangentToCLM
    (A : Tensor0SField (I := I) (M := M) ∞ 1) :
    AlternatingSection.toMultilinearSection
      (F := E) (E := (TangentSpace I : M → Type _))
      (ofCotangent (fun x => cotangentToCLM (A x)) (cotangentToCLM_contMDiff A)) = A := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro z
  change A x (fun _ : Fin 1 => z 0) = A x z
  congr 1
  funext i
  fin_cases i
  rfl

/-- Every smooth alternating one-form is the covector section obtained
by evaluating its underlying rank-one tensor. -/
theorem ofCotangent_cotangentToCLM_toMultilinear
    (alpha : DifferentialForm I M 1) :
    let A : Tensor0SField (I := I) (M := M) ∞ 1 :=
      AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) alpha
    ofCotangent (fun x => cotangentToCLM (A x)) (cotangentToCLM_contMDiff A) = alpha := by
  intro A
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  exact congrArg (fun T : Tensor0SField (I := I) (M := M) ∞ 1 => T x)
    (toMultilinear_ofCotangent_cotangentToCLM A)

end RicciFlow.Geometry.Manifold

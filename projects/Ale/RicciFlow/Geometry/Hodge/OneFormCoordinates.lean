/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.OneForm
import RicciFlow.Geometry.Manifold.OneFormCoordinates

/-! # Smoothness of the actual inverse-chart pullback of a one-form

The coefficients use the actual inverse-chart derivative, so the result feeds
weak structure equations without an independently supplied coordinate field.
-/

noncomputable section
open Bundle Manifold Set ContinuousAlternatingMap
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

/-- A smooth one-form has smooth actual inverse-chart coefficients on the
whole open chart target. -/
theorem contDiffOn_oneFormInExtChart (α : DifferentialForm I M 1) (p : M) :
    ContDiffOn ℝ ∞ (oneFormInExtChart (toCotangent α) p) (extChartAt I p).target := by
  let rep : E → E [⋀^Fin 1]→L[ℝ] ℝ := fun z =>
    (trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 1) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) p
      ⟨(extChartAt I p).symm z, α ((extChartAt I p).symm z)⟩).2
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm
  have hr : ContDiffOn ℝ ∞ (fun z => L (rep z)) (extChartAt I p).target :=
    L.contDiff.comp_contDiffOn (localRep_contDiffOn α p)
  apply hr.congr
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  change α ((extChartAt I p).symm z)
    (fun _ : Fin 1 => mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z v) = L (rep z) v
  change _ = rep z (fun _ : Fin 1 => v)
  dsimp only [rep]
  rw [continuousAlternatingMap_trivializationAt_apply]
  have hy : (extChartAt I p).symm z ∈ (chartAt H p).source := by
    simpa only [extChartAt_source] using (extChartAt I p).map_target hz
  have he := TangentBundle.symmL_trivializationAt (I := I) hy
  rw [I.range_eq_univ, mfderivWithin_univ, (extChartAt I p).right_inv hz] at he
  rw [he]
  rfl

end DifferentialGeometry.DifferentialForm

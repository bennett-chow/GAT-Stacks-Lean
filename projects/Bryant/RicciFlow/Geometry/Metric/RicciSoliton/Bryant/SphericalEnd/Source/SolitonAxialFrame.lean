/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedForms

/-! # The extended frame from the actual leaf differential and normalized gradient -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Calculus.Compactness
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The differential of the tube on the initial hypersurface in a local marking.
Its first input is the normalized original gradient and its second input is the
differential of the hypersurface marking. -/
def axialFrame (b : F × (E →L[ℝ] F)) : ℝ × E →L[ℝ] F :=
  ((ContinuousLinearMap.fst ℝ ℝ E).smulRight b.1) +
    b.2.comp (ContinuousLinearMap.snd ℝ ℝ E)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] theorem axialFrame_apply (b : F × (E →L[ℝ] F)) (a : ℝ) (v : E) :
    axialFrame b (a,v) = a • b.1 + b.2 v := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Frame formation is smooth in both the moving velocity and link derivative. -/
theorem axialFrame_contDiff :
    ContDiff ℝ ∞ (axialFrame (E := E) (F := F)) := by
  have h₁ := ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) F)
    (ContinuousLinearMap.fst ℝ ℝ E)).contDiff.comp (contDiff_fst (F := E →L[ℝ] F) (n := ∞))
  have h₂ : ContDiff ℝ ∞
      (fun q : F × (E →L[ℝ] F) => q.2.comp (ContinuousLinearMap.snd ℝ ℝ E)) :=
    contDiff_snd.clm_comp contDiff_const
  exact h₁.add h₂

/-- Convergence of the normalized ambient gradient and of the marked leaf in
ordinary spatial coordinates supplies all jets of the full translated frame. -/
theorem axialFrame_convergence {U : Set E} (hU : IsOpen U) {y : ℕ → E → F} {y₀ : E → F}
    (hy : MapCInfConvergenceOnCompacts U y y₀) (hyc : ∀ n, ContDiffOn ℝ ∞ (y n) U)
    (hy₀ : ContDiffOn ℝ ∞ y₀ U) {v : ℕ → E → F} {v₀ : E → F}
    (hv : MapCInfConvergenceOnCompacts U v v₀) (hvc : ∀ n, ContDiffOn ℝ ∞ (v n) U)
    (hv₀ : ContDiffOn ℝ ∞ v₀ U) :
    MapCInfConvergenceOnCompacts U
      (fun n x => axialFrame (v n x, fderiv ℝ (y n) x))
      (fun x => axialFrame (v₀ x, fderiv ℝ y₀ x)) := by
  have hc (n : ℕ) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (y n) x) U :=
    (hyc n).fderiv_of_isOpen hU le_rfl
  have h₀ : ContDiffOn ℝ ∞ (fun x => fderiv ℝ y₀ x) U :=
    hy₀.fderiv_of_isOpen hU le_rfl
  have hpair := mapCInfConvergence_prodMk hU hv (hy.fderivOn hU hyc hy₀) hvc hv₀ hc h₀
  exact MapCInfConvergenceOnCompacts.comp_of_finiteDimensional hU isOpen_univ hpair
    (mapCInfConvergence_const axialFrame) (fun n => (hvc n).prodMk (hc n)) (hv₀.prodMk h₀)
    (fun _ => axialFrame_contDiff.contDiffOn) axialFrame_contDiff.contDiffOn (mapsTo_univ _ _)
    (fun _ => mapsTo_univ _ _)

end BryantBlueprint.SteadyTranslation

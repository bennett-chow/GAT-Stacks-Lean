/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitGeometricExtraction
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.ConnectionEvaluation
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative

/-! # Actual gradient coordinate jets from scalar and metric convergence -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinate evaluation of the inverse metric applied to the actual scalar differential. -/
def centeredGradientEvaluation
    (J : (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) × (E →L[ℝ] ℝ)) : E :=
  ∑ i, (∑ j, J.1 i j * J.2 (chartModelBasis E j)) • chartModelBasis E i

/-- The coordinate gradient is a smooth algebraic operation on inverse metric and differential. -/
theorem centeredGradientEvaluation_contDiff :
    ContDiff ℝ ∞ (centeredGradientEvaluation (E := E)) := by
  unfold centeredGradientEvaluation
  fun_prop

/-- Actual scalar convergence and actual inverse metric convergence imply convergence of
all gradient coordinate jets. -/
theorem centeredLimit_gradient_coordinate_jets
    {W : Set E} (hW : IsOpen W)
    (A : ℕ → E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
    (ALim : E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
    (u : ℕ → E → ℝ) (uLim : E → ℝ)
    (hA : MapCInfConvergenceOnCompacts W A ALim)
    (hAs : ∀ n, ContDiffOn ℝ ∞ (A n) W) (hALim : ContDiffOn ℝ ∞ ALim W)
    (hu : MapCInfConvergenceOnCompacts W u uLim)
    (hus : ∀ n, ContDiffOn ℝ ∞ (u n) W) (huLim : ContDiffOn ℝ ∞ uLim W) :
    MapCInfConvergenceOnCompacts W
      (fun n z => centeredGradientEvaluation (A n z, fderiv ℝ (u n) z))
      (fun z => centeredGradientEvaluation (ALim z, fderiv ℝ uLim z)) := by
  have hdu := hu.fderivOn hW hus huLim
  have hdus := fun n => (hus n).fderiv_of_isOpen hW (m := ∞) (by simp)
  have hduLim := huLim.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hpair := mapCInfConvergence_prodMk hW hA hdu hAs hALim hdus hduLim
  exact MapCInfConvergenceOnCompacts.comp hW isOpen_univ hpair
    (mapCInfConvergence_const centeredGradientEvaluation)
    (fun n => (hAs n).prodMk (hdus n)) (hALim.prodMk hduLim)
    (fun _ => centeredGradientEvaluation_contDiff.contDiffOn)
    centeredGradientEvaluation_contDiff.contDiffOn (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)

section Chart
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The algebraic expression is exactly the chart representation of the genuine gradient. -/
theorem centeredGradientEvaluation_eq_chart_gradient
    (g : SmoothRiemannianMetric I M) (u : M → ℝ) (p x : M)
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hxint : extChartAt I p x ∈ interior (extChartAt I p).target) :
    centeredGradientEvaluation
      ((fun i j => chartInvGramOnE g p i j (extChartAt I p x)),
        fderiv ℝ (scalarOnE (I := I) p u) (extChartAt I p x)) =
      chartESectionRepr (I := I) p (gradFun g u) x := by
  have hxsrc : x ∈ (extChartAt I p).source := by
    simpa only [trivializationAt_baseSet_eq_chartAt_source,
      extChartAt_source_eq_chartAt_source] using hx
  unfold chartESectionRepr
  rw [← gradChartLocal_eq_gradFun g p hu hx hxint]
  unfold gradChartLocal
  simp only [map_sum, map_smul]
  simp only [centeredGradientEvaluation, gradChartCoeff_def, chartInvGramOnE_def,
    (extChartAt I p).left_inv hxsrc, partialDeriv]
  congr 1
  funext i
  congr 1
  change chartModelBasis E i = trivToE (I := I) p x
    (trivFromE (I := I) p x (chartModelBasis E i))
  rw [trivToE_trivFromE (I := I) p hx]

/-- Genuine metric and scalar convergence gives actual all-order gradient field
convergence in the same fixed chart. -/
theorem centeredLimit_actual_gradient_coordinate_jets
    (g : ℕ → SmoothRiemannianMetric I M) (gLim : SmoothRiemannianMetric I M)
    (u : ℕ → C^∞⟮I, M; ℝ⟯) (uLim : C^∞⟮I, M; ℝ⟯) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) (g n) p i j) (chartGramOnE (I := I) gLim p i j))
    (hu : MapCInfConvergenceOnCompacts W
      (fun n => scalarOnE (I := I) p (u n)) (scalarOnE (I := I) p uLim)) :
    MapCInfConvergenceOnCompacts W
      (fun n => chartESectionRepr (I := I) p (gradFun (g n) (u n)) ∘ (extChartAt I p).symm)
      (chartESectionRepr (I := I) p (gradFun gLim uLim) ∘ (extChartAt I p).symm) := by
  have hAs (n : ℕ) := contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
    (chartInvGramOnE_contDiffOn (g n) p i j).mono hWt
  have hAL := contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
    (chartInvGramOnE_contDiffOn gLim p i j).mono hWt
  have hA := mapCInfConvergence_pi hW (fun i =>
    mapCInfConvergence_pi hW
      (fun j => mapCInfConvergence_chartInvGram_of_gram g gLim p hW hWt hgram i j)
      (fun j n => (chartInvGramOnE_contDiffOn (g n) p i j).mono hWt)
      (fun j => (chartInvGramOnE_contDiffOn gLim p i j).mono hWt))
    (fun i n => contDiffOn_pi.mpr fun j =>
      (chartInvGramOnE_contDiffOn (g n) p i j).mono hWt)
    (fun i => contDiffOn_pi.mpr fun j =>
      (chartInvGramOnE_contDiffOn gLim p i j).mono hWt)
  have hh := centeredLimit_gradient_coordinate_jets hW _ _ _ _ hA hAs hAL hu
    (fun n => (scalarOnE_contDiffOn p (u n).contMDiff).mono hWt)
    ((scalarOnE_contDiffOn p uLim.contMDiff).mono hWt)
  have he (G : SmoothRiemannianMetric I M) (v : C^∞⟮I, M; ℝ⟯) (z : E) (hz : z ∈ W) :
      centeredGradientEvaluation
        ((fun i j => chartInvGramOnE G p i j z), fderiv ℝ (scalarOnE (I := I) p v) z) =
        chartESectionRepr (I := I) p (gradFun G v) ((extChartAt I p).symm z) := by
    let y := (extChartAt I p).symm z
    have hyt : y ∈ (extChartAt I p).source := (extChartAt I p).map_target (hWt hz)
    have hbase : y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      simpa only [trivializationAt_baseSet_eq_chartAt_source (I := I),
        ← extChartAt_source_eq_chartAt_source (I := I)] using hyt
    have hyint : extChartAt I p y ∈ interior (extChartAt I p).target := by
      rw [show extChartAt I p y = z from (extChartAt I p).right_inv (hWt hz)]
      exact (interior_maximal hWt hW) hz
    have he := centeredGradientEvaluation_eq_chart_gradient G v p y
      (v.contMDiff.mdifferentiableAt (by simp)) hbase hyint
    simpa only [y, (extChartAt I p).right_inv (hWt hz)] using he
  exact hh.congr hW (fun n z hz => (he (g n) (u n) z hz).symm)
    (fun z hz => (he gLim uLim z hz).symm)

end Chart
end RicciFlow.VolumeDichotomy

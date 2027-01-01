/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.ChartGram
import RicciFlow.Analysis.Calculus.BilinearConvergence
import DifferentialGeometry.Bundle.TangentOpenRestriction
import DifferentialGeometry.Topology.SigmaCompactOpen

/-! # Intrinsic convergence and actual coefficients on a model open set -/
set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem model_open_chart_target (U : Opens E) (a : U) :
    (extChartAt 𝓘(ℝ, E) a).target = (U : Set E) := by
  let _ : Nonempty U := ⟨a⟩
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr]

private theorem model_open_chart_basis (U : Opens E) (a x : U)
    (i : Fin (Module.finrank ℝ E)) :
    chartBasisVecFiber (I := 𝓘(ℝ, E)) a i x = chartModelBasis E i := by
  let _ : Nonempty U := ⟨a⟩
  have hx : x ∈ (chartAt E a).source := by
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_univ _
  unfold chartBasisVecFiber
  rw [TangentBundle.symmL_trivializationAt_eq_core hx,
    tangentCoordChange_opens (I := 𝓘(ℝ, E)) a x x (mem_univ _),
    TangentBundle.coordChange_model_space]
  rfl

private theorem model_open_chartGram_eq (U : Opens E) (a : U)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (z : U) (v w : E), g.inner z v w = B z v w)
    (i j : Fin (Module.finrank ℝ E)) :
    EqOn (chartGramOnE g a i j)
      (fun x => B x (chartModelBasis E i) (chartModelBasis E j)) U := by
  intro x hx
  let z : U := (extChartAt 𝓘(ℝ, E) a).symm x
  have hz : (z : E) = x := by
    have ht : x ∈ (extChartAt 𝓘(ℝ, E) a).target := by
      rw [model_open_chart_target]
      exact hx
    have hr := (extChartAt 𝓘(ℝ, E) a).right_inv ht
    exact hr
  change g.inner z (chartBasisVecFiber a i z) (chartBasisVecFiber a j z) = _
  rw [model_open_chart_basis, model_open_chart_basis, hB, hz]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Intrinsic smooth metric convergence on a model open set gives ordinary
smooth convergence of the same raw bilinear coefficients there. -/
theorem coefficients_convergence_of_metric_convergence (U : Opens E) (a : U)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (g₀ R : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (B : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ) (B₀ : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hBcd : ∀ n, ContDiffOn ℝ ∞ (B n) U) (hB₀cd : ContDiffOn ℝ ∞ B₀ U)
    (hB : ∀ (n : ℕ) (z : U) (v w : E), (G n).inner z v w = B n z v w)
    (hB₀ : ∀ (z : U) (v w : E), g₀.inner z v w = B₀ z v w)
    (hconv : MetricCInfConvergenceOnCompacts G g₀ R) :
    MapCInfConvergenceOnCompacts (U : Set E) B B₀ := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) U.isOpen)
  apply RicciFlow.Analysis.mapCInf_bilinear_of_basis_entries
    (chartModelBasis E) U.isOpen B B₀ hBcd hB₀cd
  intro i j
  have hc := metric_convergence_chartGram G g₀ R hconv a i j
  rw [model_open_chart_target] at hc
  exact hc.congr U.isOpen (fun n => (model_open_chartGram_eq U a (G n) (B n) (hB n) i j).symm)
    (model_open_chartGram_eq U a g₀ B₀ hB₀ i j).symm

end RicciFlow.Geometry.Metric

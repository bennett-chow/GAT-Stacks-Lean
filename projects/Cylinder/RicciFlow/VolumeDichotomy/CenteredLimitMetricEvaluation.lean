/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitTensorEvaluation
import RicciFlow.VolumeDichotomy.SectionalEvolutionNativeFrames
import RicciFlow.VolumeDichotomy.CenteredLimitCoefficients
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence

/-! # Actual metric and Ricci evaluations under smooth metric convergence -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A convergent real family is eventually absolutely bounded. -/
theorem centeredLimit_abs_bound {α : Type*} {l : Filter α} {u : α → ℝ} {a : ℝ}
    (hu : Tendsto u l (𝓝 a)) : ∃ C : ℝ, ∀ᶠ n in l, |u n| ≤ C := by
  refine ⟨|a|+1, ?_⟩
  exact (hu.abs.eventually_lt_const (by linarith : |a| < |a|+1)).mono fun _ h => h.le

/-- Genuine smooth metric convergence controls actual inner products at a point. -/
theorem centeredLimit_inner_tendsto
    (g : ℕ → SmoothRiemannianMetric I M) (gLim gRef : SmoothRiemannianMetric I M)
    (hc : MetricCInfConvergenceOnCompacts g gLim gRef) (x : M)
    (v w : ℕ → TangentSpace I x) (vLim wLim : TangentSpace I x)
    (hv : Tendsto v atTop (𝓝 vLim)) (hw : Tendsto w atTop (𝓝 wLim)) :
    Tendsto (fun n => (g n).inner x (v n) (w n)) atTop (𝓝 (gLim.inner x vLim wLim)) := by
  have hx := mem_extChartAt_source (I := I) x
  have hb : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    simpa only [trivializationAt_baseSet_eq_chartAt_source (I := I),
      ← extChartAt_source_eq_chartAt_source (I := I)] using hx
  apply centeredLimit_tensor_evaluation_tendsto x x hb _ _ v w vLim wLim
  · intro i j
    have hh := tendsto_of_cInf
      (chartGram_mapCInf_of_metricConvergence g gLim gRef hc x i j)
      ((extChartAt I x).map_source hx)
    simpa only [chartGramOnE_def, chartGramMatrix_apply, (extChartAt I x).left_inv hx] using hh
  · exact ((trivToE (I := I) x x).continuous.tendsto _).comp hv
  · exact ((trivToE (I := I) x x).continuous.tendsto _).comp hw

/-- Genuine smooth metric convergence controls actual Ricci evaluations at a point. -/
theorem centeredLimit_ricci_tendsto
    (g : ℕ → SmoothRiemannianMetric I M) (gLim gRef : SmoothRiemannianMetric I M)
    (hc : MetricCInfConvergenceOnCompacts g gLim gRef) (x : M)
    (v w : ℕ → TangentSpace I x) (vLim wLim : TangentSpace I x)
    (hv : Tendsto v atTop (𝓝 vLim)) (hw : Tendsto w atTop (𝓝 wLim)) :
    Tendsto (fun n => ricciTensor (g n) x (v n) (w n)) atTop
      (𝓝 (ricciTensor gLim x vLim wLim)) := by
  have hx := mem_extChartAt_source (I := I) x
  have hb : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    simpa only [trivializationAt_baseSet_eq_chartAt_source (I := I),
      ← extChartAt_source_eq_chartAt_source (I := I)] using hx
  have hgood := (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source x x).mpr hx
  apply centeredLimit_tensor_evaluation_tendsto x x hb _ _ v w vLim wLim
  · intro i j
    have hh := tendsto_of_cInf (mapCInfConvergence_chartRicci_of_gram g gLim x
      (isOpen_extChartAt_target x) Subset.rfl
      (fun i j => chartGram_mapCInf_of_metricConvergence g gLim gRef hc x i j) i j)
      ((extChartAt I x).map_source hx)
    simpa only [← ricciTensor_chartBasisVec_alpha_eq _ x i j hgood] using hh
  · exact ((trivToE (I := I) x x).continuous.tendsto _).comp hv
  · exact ((trivToE (I := I) x x).continuous.tendsto _).comp hw

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitGradientParallel

/-! # Actual gradient vector convergence from the terminal scalar extraction -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The genuine gradient vectors converge in the actual tangent fiber topology. -/
theorem centeredLimit_actual_gradient_tendsto
    (g : ℕ → SmoothRiemannianMetric I M) (gLim : SmoothRiemannianMetric I M)
    (u : ℕ → C^∞⟮I, M; ℝ⟯) (F : C^∞⟮I, M; ℝ⟯) (p x : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hx : x ∈ (extChartAt I p).source) (hxW : extChartAt I p x ∈ W)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) (g n) p i j) (chartGramOnE (I := I) gLim p i j))
    (hu : MapCInfConvergenceOnCompacts W
      (fun n => scalarOnE (I := I) p (u n)) (scalarOnE (I := I) p F)) :
    Tendsto (fun n => gradFun (g n) (u n) x) atTop (𝓝 (gradFun gLim F x)) := by
  have hc := centeredLimit_actual_gradient_coordinate_jets g gLim u F p hW hWt hgram hu
  have hb : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa only [trivializationAt_baseSet_eq_chartAt_source (I := I),
      ← extChartAt_source_eq_chartAt_source (I := I)] using hx
  have hval : Tendsto
      (fun n => chartESectionRepr (I := I) p (gradFun (g n) (u n)) x) atTop
      (𝓝 (chartESectionRepr (I := I) p (gradFun gLim F) x)) := by
    simpa only [Function.comp_apply, (extChartAt I p).left_inv hx] using
      tendsto_of_cInf hc hxW
  change Tendsto (fun n => trivToE (I := I) p x (gradFun (g n) (u n) x)) atTop
    (𝓝 (trivToE (I := I) p x (gradFun gLim F x))) at hval
  have hh := ((trivFromE (I := I) p x).continuous.tendsto _).comp hval
  change Tendsto
    (fun n => trivFromE (I := I) p x (trivToE (I := I) p x (gradFun (g n) (u n) x)))
    atTop (𝓝 (trivFromE (I := I) p x (trivToE (I := I) p x (gradFun gLim F x)))) at hh
  simpa only [trivFromE_trivToE (I := I) p hb] using hh

end RicciFlow.VolumeDichotomy

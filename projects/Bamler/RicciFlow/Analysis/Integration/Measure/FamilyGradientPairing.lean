/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing
import Mathlib.Topology.Instances.Matrix

/-! # Parameter continuity and measurability of actual weak gradient pairings -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace P]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For fixed scalar functions, even nonsmooth ones, actual gradient pairings
vary continuously with the metric coefficients at the selected point. -/
theorem continuous_family_inner_gradientFun
    (g : P → SmoothRiemannianMetric I M) (f h : M → ℝ) (x : M)
    (hg : ∀ i j : Fin (Module.finrank ℝ E),
      Continuous (fun p => chartGramMatrix (g p) x x i j)) :
    Continuous (fun p => (g p).inner x (gradientFun (g p) f x) (gradientFun (g p) h x)) := by
  classical
  have hm : Continuous (fun p => chartGramMatrix (g p) x x) :=
    continuous_pi fun i => continuous_pi (hg i)
  have hdet (p : P) : (chartGramMatrix (g p) x x).det ≠ 0 :=
    (chartGramMatrix_posDef (g p) x (mem_baseSet_trivializationAt E (TangentSpace I) x)).det_pos.ne'
  have hinv : Continuous (fun p => chartInvGramMatrix (g p) x x) := by
    unfold chartInvGramMatrix
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hm.matrix_det.inv₀ hdet).smul hm.matrix_adjugate
  have heq : (fun p => (g p).inner x (gradientFun (g p) f x) (gradientFun (g p) h x)) =
      (fun p => ∑ i, ∑ j, chartInvGramMatrix (g p) x x i j *
        fderiv ℝ (scalarOnE (I := I) x f) (extChartAt I x x) (chartModelBasis E j) *
        fderiv ℝ (scalarOnE (I := I) x h) (extChartAt I x x) (chartModelBasis E i)) := by
    funext p
    rw [inner_gradientFun_eq_chartGradientBilin_of_mem_source (g p) x f h
      (mem_chart_source H x), chartGradientBilin_apply]
  rw [heq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((continuous_apply j).comp ((continuous_apply i).comp hinv)).mul continuous_const)
      |>.mul continuous_const

/-- Continuous metric coefficients and the measurable actual derivative give
jointly measurable weak gradient pairings for fixed tests. No smoothness or
Lipschitz hypothesis on those tests is needed for this measurability statement. -/
theorem measurable_family_inner_gradientFun
    [LindelofSpace M] [TopologicalSpace.MetrizableSpace P] [SecondCountableTopology P]
    [MeasurableSpace P] [OpensMeasurableSpace P]
    (g : P → SmoothRiemannianMetric I M) (f h : M → ℝ)
    (hg : ∀ x : M, ∀ i j : Fin (Module.finrank ℝ E),
      Continuous (fun p => chartGramMatrix (g p) x x i j)) :
    Measurable (fun p : P × M => (g p.1).inner p.2
      (gradientFun (g p.1) f p.2) (gradientFun (g p.1) h p.2)) := by
  exact measurable_uncurry_of_continuous_of_measurable
    (fun x => continuous_family_inner_gradientFun g f h x (hg x))
    (fun p => measurable_inner_gradientFun (g p) f h)

end RicciFlow.Analysis.Integration.Measure

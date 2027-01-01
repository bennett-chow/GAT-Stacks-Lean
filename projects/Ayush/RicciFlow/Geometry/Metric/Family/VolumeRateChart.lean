/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.TimeTraceCongruence
import RicciFlow.Geometry.Metric.Family.TimeCoefficients
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import DifferentialGeometry.Analysis.Integration.Measure.Family.Decomposition
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Analysis.Calculus.TimeJet.EndpointJets

/-! # Actual volume-rate coefficients in a fixed chart through both endpoints -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Matrix BigOperators
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual endpoint-safe volume rate can be computed in any fixed chart
frame containing the point, with time derivatives within the original slab. -/
theorem volumeRateWithin_eq_chart_trace
    (g : ℝ → SmoothRiemannianMetric I M) {a b t : ℝ} (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (ht : t ∈ Icc a b) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    volumeRateWithin g a b t x = (1 / 2 : ℝ) *
      Matrix.trace ((chartGramMatrix (g t) p x)⁻¹ * Matrix.of (fun i j =>
        derivWithin (fun r => chartGramMatrix (g r) p x i j) (Icc a b) t)) := by
  classical
  have hxx := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  let P := transitionMatrix (I := I) p x x
  have hP : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (transitionMatrix_isUnit p x hx hxx)
  have hG : IsUnit (chartGramMatrix (g t) p x).det :=
    (chartGramMatrix_det_pos (g t) p hx).ne'.isUnit
  have hd (i j : Fin (Module.finrank ℝ E)) : DifferentiableWithinAt ℝ
      (fun r => chartGramMatrix (g r) p x i j) (Icc a b) t :=
    ((hg.contDiffOn_inner x (chartBasisVecFiber p i x)
      (chartBasisVecFiber p j x)).differentiableOn (by simp)) t ht
  have hh := RicciFlow.Analysis.Matrix.trace_inv_mul_derivWithin_congruence
    (fun r => chartGramMatrix (g r) p x) (fun r => chartGramMatrix (g r) x x)
    P P⁻¹ (Matrix.mul_nonsing_inv P hP) (Matrix.nonsing_inv_mul P hP)
    ht (uniqueDiffOn_Icc hab t ht) hG hd
    (fun r _ => chartGramMatrix_pullback_eq_mul (g r) p x hx hxx)
  exact congrArg (fun z : ℝ => (1 / 2 : ℝ) * z) hh

variable [I.Boundaryless]

/-- In a fixed true chart, the actual within-time volume rate is jointly smooth
on the whole original closed slab. Its time derivative is computed within that
slab, so arbitrary off-slab values of the total metric family are irrelevant. -/
theorem volumeRateWithin_chart_contDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (p : M) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E =>
      volumeRateWithin g a b q.1 ((extChartAt I p).symm q.2))
      (Icc a b ×ˢ (extChartAt I p).target) := by
  have hgram (i j : Fin (Module.finrank ℝ E)) :=
    chartGramOnE_joint_contDiffOn g (Icc a b) hg.contMDiffOn p i j
  have hd (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun q : ℝ × E =>
        derivWithin (fun r => chartGramOnE (g r) p i j q.2) (Icc a b) q.1)
        (Icc a b ×ˢ (extChartAt I p).target) := by
    simpa only [iteratedDerivWithin_one] using
      DifferentialGeometry.Analysis.time_iteratedDerivWithin_contDiffOn
        (uniqueDiffOn_Icc hab) (isOpen_extChartAt_target p) (hgram i j) 1
  have hi (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun q : ℝ × E => chartInvGramOnE (g q.1) p i j q.2)
        (Icc a b ×ˢ (extChartAt I p).target) := by
    simpa only [(isOpen_extChartAt_target p).interior_eq] using
      chartInvGramOnE_contDiffOn_of_contMDiffOn g hg.contMDiffOn p i j
  have hh : ContDiffOn ℝ ∞ (fun q : ℝ × E => (1 / 2 : ℝ) *
      ∑ i, ∑ j, chartInvGramOnE (g q.1) p i j q.2 *
        derivWithin (fun r => chartGramOnE (g r) p j i q.2) (Icc a b) q.1)
      (Icc a b ×ˢ (extChartAt I p).target) :=
    contDiffOn_const.mul (ContDiffOn.sum fun i _ =>
      ContDiffOn.sum fun j _ => (hi i j).mul (hd j i))
  apply hh.congr
  intro q hq
  rw [volumeRateWithin_eq_chart_trace g hab hg hq.1 p _
    (extChartAt_symm_mem_trivializationAt_baseSet p hq.2)]
  rfl
end RicciFlow.Geometry.Metric.Family

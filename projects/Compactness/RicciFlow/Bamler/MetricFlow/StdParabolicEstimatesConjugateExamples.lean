/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesConjugate
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lemma 9.15(a) at order zero on the static flat plane

A non-vacuity check for `Bamler.StdParabolic.conclA_order_zero` (journal Lemma 9.15(a) at order
`(0, 0)`, `τ = r²`, dimension `n ≥ 2`). The flow is the static flat plane `ℝ²`
(`EuclideanSpace ℝ (Fin 2)` with DifferentialGeometry's `euclideanMetric`, constant on all
times), and the conjugate heat solution is the non-constant, time-independent linear function
`v(t, y) = y₀ / 4`.

* `isSolutionOn_planeFlow`: the static flat plane is a Ricci flow (its Ricci tensor vanishes).
* `isConjugateHeatOn_linearSolution`: `v` solves `□* v = 0`: its Laplacian vanishes, and so does
  the trace term `½ tr ∂_t g` of the static metric.
* `plane_hypA`: `HypA` holds at `x = 0`, `t = 0`, `r = 1`, `τ = r² = 1`, with `α = 1/2`
  (`|B(0, 1)| = π`) and `∫_{B(0,1)} |v| ≤ π/4 ≤ 1`.
* `plane_conclA`: the conclusion of Lemma 9.15(a) at order `(0, 0)` for this instance, with the
  constant `conjConstA 2 (1/2)`, obtained from `conclA_order_zero`.
* `linearSolution_ne_const`: the solution is not constant in space.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `chartGramOnE_plane` from private
`euclideanMetric_chartGramOnE` in `Geometry/Metric/Euclidean/Curvature.lean`;
`chartChristoffel_plane` from `euclideanMetric_chartChristoffel_eq_zero` in
`Geometry/Metric/Euclidean/Curvature.lean`. Changes: specialised from a Euclidean space `E` (model
`𝓘(ℝ, E)`) to the plane (model `𝓡 2`), renamed and stated publicly; copied because DG's module
cannot be imported next to `Geometry/Metric/RicciSoliton/Models`.
-/

open Set Filter Bundle MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Bamler.StdParabolic.FlatPlane

/-- The Euclidean plane `ℝ²`, modelled on itself. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The static flat plane as a DifferentialGeometry Ricci flow on the whole time line. -/
def planeFlow : SolutionOn (I := 𝓡 2) (M := Plane) (RealTimeInterval.univ 0) :=
  SolutionOn.const (euclideanMetric (E := Plane)) _

/-- Every time slice of `planeFlow` is the flat metric. -/
@[simp] theorem planeFlow_metric (s : ℝ) :
    planeFlow.base.metric s = euclideanMetric (E := Plane) :=
  rfl

/-- The static flat plane is a Ricci flow. -/
theorem isSolutionOn_planeFlow : IsSolutionOn planeFlow :=
  isSolutionOn_const_of_ricciTensor_eq_zero _
    (fun x v w => DifferentialGeometry.Geometry.euclideanMetric_ricciTensor x v w) _

/-- The curvature of the static flat plane vanishes. -/
theorem curvDerivNorm_planeFlow (s : ℝ) (z : Plane) :
    curvDerivNorm 0 (planeFlow.base.metric s) z = 0 := by
  have : CompleteSpace Plane := inferInstance
  have h : curvDerivNormSq 0 (planeFlow.base.metric s) z =
      Tensor0SBundle.normSq0S (I := 𝓡 2) (euclideanMetric (E := Plane)) z 4
        (0 : Tensor0SSpace 4 (𝓡 2) z) := by
    change Tensor0SBundle.normSq0S (I := 𝓡 2) (euclideanMetric (E := Plane)) z 4
      (metricRm04At (euclideanMetric (E := Plane)) z) = _
    rw [DifferentialGeometry.Geometry.euclideanMetric_metricRm04At_eq_zero]
  rw [curvDerivNorm, h]
  simp only [Tensor0SBundle.normSq0S, Tensor0SBundle.inner0S]
  rw [(MetricFiberData.inner_self_eq_zero_iff _ (0 : Tensor0SSpace 4 (𝓡 2) z)).2 rfl,
    Real.sqrt_zero]

/-- The Riemannian distance of the flat plane is the Euclidean distance. -/
theorem riemannianEDistOf_plane (x y : Plane) :
    riemannianEDistOf (euclideanMetric (E := Plane)) x y = edist x y := by
  have hmetric : euclideanMetric (E := Plane) =
      DifferentialGeometry.Geometry.standardEuclideanMetric Plane := rfl
  rw [hmetric]
  exact DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric x y

/-- The unit Riemannian ball of the flat plane at the origin is the Euclidean unit ball. -/
theorem unitBall_plane :
    {y | riemannianEDistOf (euclideanMetric (E := Plane)) 0 y < ENNReal.ofReal 1} =
      Metric.ball (0 : Plane) 1 := by
  ext y
  simp only [mem_ofPred_eq, Metric.mem_ball, riemannianEDistOf_plane, edist_dist,
    ENNReal.ofReal_lt_ofReal_iff one_pos, dist_comm]

attribute [local instance] Classical.propDecidable in
/-- The chart Gram matrix of the flat metric is constant (a copy of the private lemma
`euclideanMetric_chartGramOnE` of DifferentialGeometry's `Geometry/Metric/Euclidean/Curvature`,
which cannot be imported next to `Geometry/Metric/RicciSoliton/Models`: both declare
`euclideanMetric_metricRm04At_eq_zero`). -/
theorem chartGramOnE_plane (x : Plane) (i j : Fin (Module.finrank ℝ Plane)) :
    chartGramOnE (I := 𝓡 2) (euclideanMetric (E := Plane)) x i j =
      fun _ => inner ℝ (chartModelBasis Plane i) (chartModelBasis Plane j) := by
  funext y
  simp only [chartGramOnE, chartGramMatrix, Matrix.of_apply, chartBasisVecFiber]
  simp only [TangentBundle.symmL_model_space]
  rw [DifferentialGeometry.euclideanMetric_inner]
  change inner ℝ ((1 : Plane →L[ℝ] Plane) (chartModelBasis Plane i))
      ((1 : Plane →L[ℝ] Plane) (chartModelBasis Plane j)) = _
  rfl

/-- The chart Christoffel symbols of the flat metric vanish (a copy of DifferentialGeometry's
`euclideanMetric_chartChristoffel_eq_zero`, see `chartGramOnE_plane`). -/
theorem chartChristoffel_plane (x : Plane) (i j k : Fin (Module.finrank ℝ Plane)) :
    chartChristoffel (I := 𝓡 2) (euclideanMetric (E := Plane)) x i j k = 0 := by
  funext y
  rw [chartChristoffel_def]
  simp_rw [chartGramOnE_plane]
  simp [partialDeriv]

/-- The coordinate projection `y ↦ y₀`. -/
def coord : Plane →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

/-- The non-constant time-independent solution `v(t, y) = y₀ / 4`. -/
def linearSolution (_t : ℝ) (y : Plane) : ℝ := (1 / 4 : ℝ) * coord y

/-- The spatial profile `y ↦ y₀ / 4` is smooth. -/
theorem contDiff_linearSolution : ContDiff ℝ ∞ fun y : Plane => (1 / 4 : ℝ) * coord y :=
  contDiff_const.mul coord.contDiff

/-- The flat Laplacian of the linear function `y ↦ y₀ / 4` vanishes. -/
theorem laplacian_linearSolution (s : ℝ) (x : Plane) :
    laplacian (Geometry.Connection.LeviCivita (planeFlow.base.metric s))
      (planeFlow.base.metric s) (linearSolution s) x = 0 := by
  have : CompleteSpace Plane := inferInstance
  have hx : x ∈ (chartAt Plane x).source := mem_chart_source Plane x
  have hf : ContDiffAt ℝ 2 (fun y : Plane => (1 / 4 : ℝ) * coord y) (extChartAt (𝓡 2) x x) :=
    (contDiff_linearSolution.of_le (by norm_cast)).contDiffAt
  have h := laplacian_comp_extChartAt (euclideanMetric (E := Plane)) x hx hf
  have hcomp : ((fun y : Plane => (1 / 4 : ℝ) * coord y) ∘ extChartAt (𝓡 2) x) =
      linearSolution s := by
    funext y
    simp [linearSolution]
  rw [hcomp] at h
  have hd2 : fderiv ℝ (fderiv ℝ fun y : Plane => (1 / 4 : ℝ) * coord y) = 0 := by
    have h1 : fderiv ℝ (fun y : Plane => (1 / 4 : ℝ) * coord y) =
        fun _ => (1 / 4 : ℝ) • coord := by
      funext y
      exact ((coord.hasFDerivAt).const_mul (1 / 4 : ℝ)).fderiv
    rw [h1]
    funext y
    exact fderiv_const_apply _
  rw [planeFlow_metric, h, hd2]
  simp only [chartChristoffel_plane, Pi.zero_apply, zero_apply, zero_mul,
    Finset.sum_const_zero, sub_zero, mul_zero]

/-- The static metric has vanishing volume rate `½ tr ∂_t g`. -/
theorem traceTimeDerivMetric_planeFlow (s : ℝ) (x : Plane) :
    traceTimeDerivMetric (𝓡 2) planeFlow.base.metric s x = 0 := by
  have h0 : (Matrix.of fun (_ : Fin (Module.finrank ℝ Plane)) (_ : Fin (Module.finrank ℝ Plane)) =>
      (0 : ℝ)) = 0 := by
    ext i j
    rfl
  simp only [traceTimeDerivMetric_eq, planeFlow_metric, deriv_const', h0, mul_zero,
    Matrix.trace_zero]

/-- `v(t, y) = y₀ / 4` solves the conjugate heat equation of the static flat plane. -/
theorem isConjugateHeatOn_linearSolution (c d : ℝ) :
    IsConjugateHeatOn planeFlow.base.metric c d linearSolution := by
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × Plane => linearSolution q.1 q.2 :=
    contDiff_linearSolution.contMDiff.comp contMDiff_snd
  refine ⟨hsm.contMDiffOn, hsm.continuous.continuousOn,
    fun _ _ => contDiff_linearSolution.contMDiff, fun t _ x => ?_⟩
  have h0 : -RicciFlow.Analysis.Heat.Evolving.sliceLaplacian planeFlow.base.metric t
      (linearSolution t) x - 1 / 2 * traceTimeDerivMetric (𝓡 2) planeFlow.base.metric t x *
        linearSolution t x = 0 := by
    rw [RicciFlow.Analysis.Heat.Evolving.sliceLaplacian, laplacian_linearSolution,
      traceTimeDerivMetric_planeFlow]
    ring
  rw [h0]
  exact hasDerivAt_const t ((1 / 4 : ℝ) * coord x)

/-- The solution `v(t, y) = y₀ / 4` is not constant in space. -/
theorem linearSolution_ne_const (t : ℝ) : linearSolution t 0 ≠ linearSolution t
    (EuclideanSpace.single 0 1) := by
  simp [linearSolution, coord]

/-- On the unit ball, `|v(t, y)| ≤ 1/4`. -/
theorem abs_linearSolution_le (t : ℝ) {y : Plane} (hy : y ∈ Metric.ball (0 : Plane) 1) :
    |linearSolution t y| ≤ 1 / 4 := by
  have hn : ‖y‖ < 1 := by simpa using hy
  have hc : |coord y| ≤ ‖y‖ := by
    have := PiLp.norm_apply_le y (0 : Fin 2)
    simpa [coord] using this
  simp only [linearSolution, abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  nlinarith [abs_nonneg (coord y)]

/-- The Euclidean unit ball is Borel measurable. -/
theorem measurableSet_ball_plane : MeasurableSet[borel Plane] (Metric.ball (0 : Plane) 1) :=
  MeasurableSpace.measurableSet_generateFrom
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Plane) 1))

/-- The Riemannian volume of the Euclidean unit ball of the flat plane is `π`. -/
theorem volume_ball_plane :
    riemannianVolumeMeasure (𝓡 2) Plane (euclideanMetric (E := Plane)) (Metric.ball 0 1) =
      ENNReal.ofReal Real.pi := by
  rw [riemannianVolumeMeasure_euclideanMetric,
    @InnerProductSpace.volume_ball_of_dim_even Plane _ _ _ (borel Plane)
      (@BorelSpace.mk Plane _ (borel Plane) rfl) _ 1 (by simp) 0 1]
  simp

/-- The volume of the unit Riemannian ball of the flat plane is `π`. -/
theorem volume_unitBall_plane :
    riemannianVolumeMeasure (𝓡 2) Plane (euclideanMetric (E := Plane))
        {y | riemannianEDistOf (euclideanMetric (E := Plane)) 0 y < ENNReal.ofReal 1} =
      ENNReal.ofReal Real.pi := by
  rw [unitBall_plane, volume_ball_plane]

/-- **`HypA` on the static flat plane** at `x = 0`, `t = 0`, `r = 1`, `τ = r² = 1`, `α = 1/2`, for
the non-constant solution `v(t, y) = y₀ / 4`. -/
theorem plane_hypA : HypA planeFlow linearSolution 0 0 1 (1 ^ 2) (1 / 2) where
  r_pos := one_pos
  tau_pos := by norm_num
  tau_le := le_rfl
  isCompact_closure := by
    change IsCompact (closure
      {y | riemannianEDistOf (euclideanMetric (E := Plane)) 0 y < ENNReal.ofReal 1})
    rw [unitBall_plane]
    exact (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  volume_ge := by
    change ENNReal.ofReal (1 / 2 * 1 ^ Module.finrank ℝ Plane) ≤
      riemannianVolumeMeasure (𝓡 2) Plane (euclideanMetric (E := Plane))
        {y | riemannianEDistOf (euclideanMetric (E := Plane)) 0 y < ENNReal.ofReal 1}
    rw [volume_unitBall_plane, one_pow, mul_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
  carrier := subset_univ _
  regular := subset_univ _
  curvature := fun p _ => by rw [curvDerivNorm_planeFlow]; norm_num
  conjugate := isConjugateHeatOn_linearSolution _ _
  mass := by
    intro t' _
    change ∫⁻ y in {y | riemannianEDistOf (euclideanMetric (E := Plane)) 0 y <
        ENNReal.ofReal 1}, ENNReal.ofReal |linearSolution t' y|
          ∂riemannianVolumeMeasure (𝓡 2) Plane (euclideanMetric (E := Plane)) ≤ 1
    rw [unitBall_plane]
    calc ∫⁻ y in Metric.ball (0 : Plane) 1, ENNReal.ofReal |linearSolution t' y|
          ∂riemannianVolumeMeasure (𝓡 2) Plane (euclideanMetric (E := Plane))
        ≤ ∫⁻ _ in Metric.ball (0 : Plane) 1, ENNReal.ofReal (1 / 4)
          ∂riemannianVolumeMeasure (𝓡 2) Plane (euclideanMetric (E := Plane)) := by
          apply setLIntegral_mono' measurableSet_ball_plane
          intro y hy
          exact ENNReal.ofReal_le_ofReal (abs_linearSolution_le t' hy)
      _ = ENNReal.ofReal (1 / 4) * ENNReal.ofReal Real.pi := by
          rw [setLIntegral_const, volume_ball_plane]
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_four])

/-- **Lemma 9.15(a) at order `(0, 0)` on the static flat plane**: the conclusion `ConclA` holds for
the non-constant solution `v(t, y) = y₀ / 4` with the constant `conjConstA 2 (1/2)`. -/
theorem plane_conclA :
    ConclA planeFlow linearSolution 0 0 1 (1 ^ 2) (conjConstA 2 (1 / 2)) 0 0 := by
  have hn : 2 ≤ Module.finrank ℝ Plane := by simp
  have h := conclA_order_zero isSolutionOn_planeFlow hn (by norm_num) plane_hypA
  simpa using h

/-- The pointwise content of `plane_conclA`: `|v(s, y)| ≤ conjConstA 2 (1/2)` on
`P(0; 1/2, 1/4)`. -/
theorem plane_abs_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4)) {y : Plane} (hy : ‖y‖ < 1 / 2) :
    |linearSolution s y| ≤ conjConstA 2 (1 / 2) := by
  have hn : 2 ≤ Module.finrank ℝ Plane := by simp
  have h := (conclA_order_zero isSolutionOn_planeFlow hn (by norm_num) plane_hypA).1 rfl (s, y)
    ⟨by
      rw [show min ((1 : ℝ) ^ 2) (1 ^ 2 / 4) = 1 / 4 by norm_num, uIcc_of_le (by norm_num)]
      simpa using hs, by
      change riemannianEDistOf (euclideanMetric (E := Plane)) 0 y < ENNReal.ofReal (1 / 2)
      rw [riemannianEDistOf_plane, edist_dist, dist_comm, dist_zero_right]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hy⟩
  have hsm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (linearSolution s) := contDiff_linearSolution.contMDiff
  simp only [mixedDerivNorm, iteratedDeriv_zero] at h
  rw [funDerivNorm_zero _ hsm] at h
  simpa using h

end Bamler.StdParabolic.FlatPlane

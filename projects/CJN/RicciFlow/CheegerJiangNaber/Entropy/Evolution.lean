/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.BochnerEvolution
import RicciFlow.Geometry.Operator.SmoothAlgebra
import RicciFlow.Geometry.Operator.HessianAlgebra
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift

/-! Pointwise entropy-density evolution for a fixed metric. The identities here
do not interchange differentiation and an integral, and do not assert kernel
existence, decay at infinity, or integrated entropy monotonicity. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection
  Analysis.Parabolic.Harnack Geometry.Curvature Tensor0SBundle
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

/-- Entropy density expressed through the local Li–Yau quantity and the ordinary
logarithm. The time normalization and dimension term are retained exactly. -/
theorem PositiveHeatKernel.entropyDensity_eq_liYau (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    pointedEntropyDensity g n K.density t x y =
      2 * t * liYauQuantity g (fun s z => Real.log (K.density s x z)) t y -
        t * normGradSqFun g (fun z => Real.log (K.density t x z)) y -
        Real.log (K.density t x y) - (n : ℝ) / 2 * Real.log (4 * Real.pi * t) - n := by
  rw [pointedEntropyDensity_eq, K.laplacian_heatLogDensity n ht x y,
    K.grad_heatLogDensity n ht x y, K.liYau_eq ht x y]
  simp only [map_neg, neg_apply, neg_neg, normGradSqFun_def, heatLogDensity]
  ring

/-- Spatial smoothness of the entropy density at positive time. -/
theorem PositiveHeatKernel.entropyDensity_smooth (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (pointedEntropyDensity g n K.density t x) := by
  have hq := spatial_smooth_of_joint (K.liYau_joint_smooth x) ht
  have hh := K.log_smooth ht x
  have hG := normGradSqFun_contMDiff g hh
  have hs := (((((contMDiff_const (c := 2 * t)).mul hq).sub
    ((contMDiff_const (c := t)).mul hG)).sub hh).sub
    (contMDiff_const (c := (n : ℝ) / 2 * Real.log (4 * Real.pi * t)))).sub
    (contMDiff_const (c := (n : ℝ)))
  convert hs using 1
  funext y
  exact K.entropyDensity_eq_liYau n ht x y

/-- Expanded local drift equation for the actual entropy density. The Ricci term
has no assumed sign. The Hessian term is the metric Frobenius norm. -/
theorem PositiveHeatKernel.entropyDensity_evolution_expanded
    [NeZero (Module.finrank ℝ E)] (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    let h := fun s z => Real.log (K.density s x z)
    let W := fun s => pointedEntropyDensity g n K.density s x
    HasDerivAt (fun s => W s y)
      (laplacian (LeviCivita g) g (W t) y +
        2 * g.inner y (gradFun g (h t) y) (gradFun g (W t) y) +
        2 * liYauQuantity g h t y - 2 * t * chartHessFrobeniusSq g (h t) y -
        2 * t * ricciTensor g y (gradFun g (h t) y) (gradFun g (h t) y) -
        (n : ℝ) / (2 * t)) t := by
  let h := fun s z => Real.log (K.density s x z)
  let q := liYauQuantity g h
  let G := fun s => normGradSqFun g (h s)
  let W := fun s => pointedEntropyDensity g n K.density s x
  let c := fun s => (n : ℝ) / 2 * Real.log (4 * Real.pi * s)
  have hq := spatial_smooth_of_joint (K.liYau_joint_smooth x) ht
  have hh := K.log_smooth ht x
  have hG := normGradSqFun_contMDiff g hh
  have hqT := K.liYau_evolution ht x y
  have hGT := K.logGradient_evolution ht x y
  have hhT := (time_differentiable_of_joint (u := h) (K.log_joint_smooth x) ht y).hasDerivAt
  have hcT : HasDerivAt c ((n : ℝ) / (2 * t)) t := by
    have hc := (((hasDerivAt_id t).const_mul (4 * Real.pi)).log
      (show 4 * Real.pi * t ≠ 0 by positivity)).const_mul ((n : ℝ) / 2)
    convert hc using 1
    · rfl
    · simp only [id_eq]
      field_simp [ht.ne', Real.pi_ne_zero]
  have hWT := (((((hasDerivAt_id t).const_mul 2).mul hqT).sub
    ((hasDerivAt_id t).mul hGT)).sub hhT).sub hcT |>.sub_const (n : ℝ)
  have hWT' : HasDerivAt (fun s => W s y) _ t := hWT.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact K.entropyDensity_eq_liYau n hs x y)
  have hW : W t = fun z => (2 * t) * q t z + (-t) * G t z + (-1) * h t z +
      (-c t - n) := by
    funext z
    dsimp only [W]
    rw [K.entropyDensity_eq_liYau n ht x z]
    dsimp only [q, h, G, c]
    ring
  have hLapW := laplacian_linear_combination_three g (2 * t) (-t) (-1)
    (-c t - n) (q t) (G t) (h t) hq hG hh y
  have hGradW := gradient_linear_combination_three g (2 * t) (-t) (-1)
    (-c t - n) (q t) (G t) (h t) (x := y)
    (hq.mdifferentiable (by simp) y) (hG.mdifferentiable (by simp) y)
    (hh.mdifferentiable (by simp) y)
  rw [← hW] at hLapW hGradW
  apply hWT'.congr_deriv
  change _ = laplacian (LeviCivita g) g (W t) y +
    2 * g.inner y (gradFun g (h t) y) (gradFun g (W t) y) + 2 * q t y -
    2 * t * chartHessFrobeniusSq g (h t) y -
    2 * t * ricciTensor g y (gradFun g (h t) y) (gradFun g (h t) y) - n / (2 * t)
  rw [hLapW, ← gradient_eq_gradFun g (W t) y, hGradW]
  simp only [map_add, map_smul, smul_eq_mul, gradient_eq_gradFun]
  have hlog := K.log_evolution ht x y
  have hqe := K.liYau_eq ht x y
  dsimp only [q, h, G, id] at *
  rw [hlog, hqe]
  simp only [normGradSqFun_def]
  ring

omit [I.Boundaryless] in
/-- Negation and spatial normalization of the logarithm give the expected
negative Levi-Civita Hessian tensor. -/
theorem PositiveHeatKernel.hessian_heatLogDensity (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    hessianSec (metricCov g) (metricCov_smooth g) (heatLogDensity n K.density t x)
      (K.heatLogDensity_smooth n ht x) y =
      -hessianSec (metricCov g) (metricCov_smooth g)
        (fun z => Real.log (K.density t x z)) (K.log_smooth ht x) y := by
  simpa only [neg_one_smul] using hessianSec_eq_smul_of_gradient_eq g
    (K.heatLogDensity_smooth n ht x) (K.log_smooth ht x) (-1)
    (fun z => by simpa only [neg_one_smul] using K.grad_heatLogDensity n ht x z) y

/-- Exact fixed-metric entropy-density equation in the paper's tensor form.
The dimension is the actual manifold dimension. No integral has been
differentiated or integrated by parts in this statement. -/
theorem PositiveHeatKernel.entropyDensity_evolution
    [NeZero (Module.finrank ℝ E)] (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    let n := Module.finrank ℝ E
    let f := heatLogDensity n K.density t x
    let W := fun s => pointedEntropyDensity g n K.density s x
    HasDerivAt (fun s => W s y)
      (laplacian (LeviCivita g) g (W t) y -
        2 * g.inner y (gradFun g f y) (gradFun g (W t) y) -
        2 * t * (normSq0S g y 2
          (hessianSec (metricCov g) (metricCov_smooth g) f
            (K.heatLogDensity_smooth n ht x) y - (1 / (2 * t)) • metricTensor0S g y) +
          ricciTensor g y (gradFun g f y) (gradFun g f y))) t := by
  let n := Module.finrank ℝ E
  let f := heatLogDensity n K.density t x
  have hf := K.heatLogDensity_smooth n ht x
  have hh := K.log_smooth ht x
  have hnorm : normSq0S g y 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf y) =
      chartHessFrobeniusSq g (fun z => Real.log (K.density t x z)) y := by
    rw [K.hessian_heatLogDensity n ht x y, normSq0S_neg]
    exact hessSec_normSq g hh y
  have htrace : metricTracePair0SAt g
      (hessianSec (metricCov g) (metricCov_smooth g) f hf y) =
      laplacian (LeviCivita g) g f y :=
    (scalarLap_smooth (metricCov g) (metricCov_smooth g) g
      (leviCivitaConnectionOfMetric_isMetricCompatible g) f hf).eq_trace.symm
  apply (K.entropyDensity_evolution_expanded n ht x y).congr_deriv
  dsimp only
  rw [normSq0S_sub_smul_metricTensor0S, hnorm, htrace,
    K.grad_heatLogDensity n ht x y, K.laplacian_heatLogDensity n ht x y,
    K.liYau_eq ht x y]
  simp only [map_neg, neg_apply, neg_neg]
  dsimp only [n]
  field_simp [ht.ne']
  ring

end CheegerJiangNaber

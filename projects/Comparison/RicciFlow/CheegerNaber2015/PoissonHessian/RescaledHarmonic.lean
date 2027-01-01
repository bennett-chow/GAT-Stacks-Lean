/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.HarmonicSlope
import RicciFlow.CheegerNaber2015.PoissonHessian.ScaledEnergy
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling

/-! # First-derivative and harmonicity bounds for rescaled local comparisons -/

noncomputable section
open Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Cheng–Yau on an arbitrary radius through one converts height A·r to slope O(A). -/
theorem sqrt_gradient_le_of_harmonic_height [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g) (o : M)
    {r A c : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hA : 0 ≤ A) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g o r))
    (hh : ∀ y ∈ riemannianBallOf g o r, laplacian (LeviCivita g) g f y = 0)
    (hb : ∀ y ∈ riemannianBallOf g o r, |f y - c| ≤ A * r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o r) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {y : M} (hy : y ∈ riemannianClosedBallOf g o (r / 4)) :
    Real.sqrt (normGradSqFun g f y) ≤ harmonicSlopeFactor (Module.finrank ℝ E) * A := by
  let C := chengYauEnergyConstant (Module.finrank ℝ E)
  have hC : 0 ≤ C := (chengYauEnergyConstant_pos (NeZero.pos _)).le
  have he := normGradSq_le_chengYau_of_harmonic_bound g hg o (show 0 < r/4 by positivity)
    zero_le_one (mul_nonneg hA hr.le) (by simpa only [show 4*(r/4) = r by ring] using hf)
    (by simpa only [show 4*(r/4) = r by ring] using hb)
    (by simpa only [show 4*(r/4) = r by ring] using hh)
    (by simpa only [show 4*(r/4) = r by ring,one_pow,mul_neg_one] using hRic) hy
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (harmonicSlopeFactor_nonneg _) hA,he.trans ?_⟩
  change 4*C*((r/4)⁻¹^2+1^2)*(A*r)^2 ≤ (10 * Real.sqrt C * A)^2
  rw [mul_pow (10 * Real.sqrt C),mul_pow 10,Real.sq_sqrt hC]
  have he' : 4*C*((r/4)⁻¹^2+1^2)*(A*r)^2 = (64+4*r^2)*C*A^2 := by field_simp; ring
  rw [he']
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_one₀ hr.le hr' (n := 2)) hC) (sq_nonneg A),mul_nonneg hC (sq_nonneg A)]

omit [I.Boundaryless] [T2Space M] in
/-- Rescaling the metric by c⁻² and a harmonic height by c⁻² preserves harmonicity
and changes the gradient length by exactly c⁻¹. -/
theorem quadratic_harmonic_rescale {g : SmoothRiemannianMetric I M} {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (hh : ∀ x ∈ U, laplacian (LeviCivita g) g f x = 0) {c : ℝ} (hc : 0 < c) {x : M} (hx : x ∈ U) :
    let d := c⁻¹ ^ 2
    let G := scaleMetric d (sq_pos_of_pos (inv_pos.mpr hc)) g
    laplacian (LeviCivita G) G (d • f) x = 0 ∧
      Real.sqrt (normGradSqFun G (d • f) x) = c⁻¹ * Real.sqrt (normGradSqFun g f x) := by
  let d := c⁻¹ ^ 2
  have hd : 0 < d := sq_pos_of_pos (inv_pos.mpr hc)
  let G := scaleMetric d hd g
  have hf' : ContMDiffAt I 𝓘(ℝ) ∞ f x := hf.contMDiffAt (hU.mem_nhds hx)
  have hdf : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) f y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hfS : ContMDiffAt I 𝓘(ℝ) ∞ (d • f) x := contMDiffAt_const.mul hf'
  constructor
  · change laplacian (LeviCivita G) G (d • f) x = 0
    rw [show LeviCivita G = LeviCivita g from lcConn_scaleMetric d hd g,
      laplacian_scaleMetric d hd _ _ ((gradientFun_contMDiffAt g hfS).mdifferentiableAt (by simp)),
      laplacian_smul_at _ _ _ hdf ((gradientFun_contMDiffAt g hf').mdifferentiableAt (by simp)),
      hh x hx,mul_zero,mul_zero]
  · change Real.sqrt (normGradSqFun G (d • f) x) = _
    rw [normGradSqFun_scaleMetric]
    have hn : normGradSqFun g (d • f) x = d^2 * normGradSqFun g f x := by
      change g.inner x (gradientFun g (d • f) x) (gradientFun g (d • f) x) = _
      rw [gradientFun_const_smul _ _ (hf'.mdifferentiableAt (by simp))]
      simp only [map_smul,smul_apply,smul_eq_mul,normGradSqFun_def]
      let e := (g.inner x) (gradientFun g f x) (gradientFun g f x)
      change d * (d * e) = d ^ 2 * e
      ring
    rw [hn,show d⁻¹*(d^2 * normGradSqFun g f x) = d * normGradSqFun g f x by field_simp,
      Real.sqrt_mul hd.le,Real.sqrt_sq (inv_nonneg.mpr hc.le)]

end DifferentialGeometry.PoissonHessian

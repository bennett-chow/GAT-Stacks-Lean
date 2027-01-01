/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ChengYau
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientLipschitz

/-! Actual local gradient and Lipschitz bounds from harmonic oscillation bounds. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- Actual local harmonic oscillation bounds imply squared gradient bounds,
including zero oscillation, without an assumed gradient estimate. -/
theorem normGradSq_le_chengYau_of_harmonic_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q A c : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (hA : 0 ≤ A)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (4 * R)))
    (hbound : ∀ x ∈ riemannianBallOf g o (4 * R), |u x - c| ≤ A)
    (hharm : ∀ x ∈ riemannianBallOf g o (4 * R), laplacian (LeviCivita g) g u x = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (4 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {y : M} (hy : y ∈ riemannianClosedBallOf g o R) :
    normGradSqFun g u y ≤ 4 * chengYauEnergyConstant (Module.finrank ℝ E) *
      (R⁻¹ ^ 2 + q ^ 2) * A ^ 2 := by
  let C := chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2)
  have hC : 0 ≤ C := mul_nonneg
    (chengYauEnergyConstant_pos (NeZero.pos (Module.finrank ℝ E))).le (by positivity)
  have hopen : IsOpen (riemannianBallOf g o (4 * R)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hyU : y ∈ riemannianBallOf g o (4 * R) :=
    hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (show 0 < 4 * R by positivity)).mpr (by linarith))
  have hδ (δ : ℝ) (hδ : 0 < δ) : normGradSqFun g u y ≤ C * (2 * A + δ) ^ 2 := by
    let v := fun x => (A + δ - c) + u x
    have hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v (riemannianBallOf g o (4 * R)) :=
      contMDiffOn_const.add hu
    have hvpos : ∀ x ∈ riemannianBallOf g o (4 * R), 0 < v x := by
      intro x hx
      have hh := hbound x hx
      have hh' := neg_abs_le (u x - c)
      dsimp only [v]
      linarith
    have hvharm : ∀ x ∈ riemannianBallOf g o (4 * R),
        laplacian (LeviCivita g) g v x = 0 := by
      intro x hx
      have hnear : ∀ᶠ z in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) u z := by
        filter_upwards [hopen.mem_nhds hx] with z hz
        exact (hu.contMDiffAt (hopen.mem_nhds hz)).mdifferentiableAt (by simp)
      rw [laplacian_add_const (LeviCivita g) g (A + δ - c) hnear
        ((gradientFun_contMDiffAt g
          (hu.contMDiffAt (hopen.mem_nhds hx))).mdifferentiableAt (by simp))]
      exact hharm x hx
    have hb := normGradSq_le_chengYau_of_positive_harmonic g hg o hR hq hv hvpos hvharm hRic hy
    have hgrad : gradientFun g v y = gradientFun g u y := by
      rw [gradientFun_add g mdifferentiableAt_const
        ((hu.contMDiffAt (hopen.mem_nhds hyU)).mdifferentiableAt (by simp)),
        gradientFun_const, zero_add]
    have henergy : normGradSqFun g v y = normGradSqFun g u y := by
      simp only [normGradSqFun_def, ← gradient_eq_gradFun, hgrad]
    rw [henergy] at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply (sq_le_sq₀ (hvpos y hyU).le (show 0 ≤ 2 * A + δ by positivity)).mpr
    have hh := (le_abs_self (u y - c)).trans (hbound y hyU)
    dsimp only [v]
    linarith
  have hlim : Tendsto (fun δ : ℝ => C * (2 * A + δ) ^ 2) (𝓝[>] 0)
      (𝓝 (C * (2 * A) ^ 2)) := by
    have hc : Continuous (fun δ : ℝ => C * (2 * A + δ) ^ 2) := by fun_prop
    simpa only [add_zero] using hc.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  have hb : normGradSqFun g u y ≤ C * (2 * A) ^ 2 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin] with δ hδpos
    exact hδ δ hδpos
  apply hb.trans_eq
  dsimp only [C]
  ring


variable [T2Space (TangentBundle I M)]

/-- Local harmonic oscillation controls actual differences along canonical
minimizing paths, uniformly in the manifold and including the zero-radius ball. -/
theorem dist_le_chengYau_of_harmonic_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {r R q A c : ℝ} (hr : 0 ≤ r) (hR : 3 * r < R) (hq : 0 ≤ q) (hA : 0 ≤ A)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (4 * R)))
    (hbound : ∀ z ∈ riemannianBallOf g o (4 * R), |u z - c| ≤ A)
    (hharm : ∀ z ∈ riemannianBallOf g o (4 * R), laplacian (LeviCivita g) g u z = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (4 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x y : M} (hx : x ∈ riemannianClosedBallOf g o r)
    (hy : y ∈ riemannianClosedBallOf g o r) :
    dist (u x) (u y) ≤
      (2 * Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) * A * (R⁻¹ + q)) *
        (riemannianEDistOf g x y).toReal := by
  have hRpos : 0 < R := lt_of_le_of_lt (by positivity) hR
  have hC := (chengYauEnergyConstant_pos (NeZero.pos (Module.finrank ℝ E))).le
  let K : ℝ≥0 := ⟨2 * Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) * A * (R⁻¹ + q),
    by positivity⟩
  have hsmall : riemannianBallOf g o R ⊆ riemannianBallOf g o (4 * R) :=
    riemannianBallOf_mono g o (by linarith)
  have hgrad (z : M) (hz : z ∈ riemannianBallOf g o R) :
      Real.sqrt (g.inner z (gradFun g u z) (gradFun g u z)) ≤ K := by
    have hb := normGradSq_le_chengYau_of_harmonic_bound g hg o hRpos hq hA hu hbound hharm hRic
      (show z ∈ riemannianClosedBallOf g o R from
        (show riemannianEDistOf g o z < ENNReal.ofReal R from hz).le)
    apply (Real.sqrt_le_iff).mpr
    refine ⟨K.coe_nonneg, ?_⟩
    change normGradSqFun g u z ≤ (K : ℝ) ^ 2
    apply hb.trans
    have hsq := Real.sq_sqrt hC
    change _ ≤ (2 * Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) *
      A * (R⁻¹ + q)) ^ 2
    simp only [mul_pow, hsq]
    have hnon : 0 ≤ 8 * chengYauEnergyConstant (Module.finrank ℝ E) * A ^ 2 * R⁻¹ * q := by
      positivity
    nlinarith
  have hb := enorm_sub_le_edist_mul_of_ball_gradient_bound g hg o hr hR
    ((hu.mono hsmall).of_le (by simp)) hgrad hx hy
  have hf : riemannianEDistOf g x y * (K : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (riemannianEDistOf_ne_top g x y) ENNReal.coe_ne_top
  rw [← ofReal_norm, Real.norm_eq_abs] at hb
  have hh := ENNReal.toReal_mono hf hb
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal] at hh
  change |u y - u x| ≤ (riemannianEDistOf g x y).toReal *
    (2 * Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) * A * (R⁻¹ + q)) at hh
  simpa only [Real.dist_eq, abs_sub_comm, mul_comm] using hh

end DifferentialGeometry

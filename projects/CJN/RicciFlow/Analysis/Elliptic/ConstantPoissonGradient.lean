/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.ScaledPoissonMeanValue
import RicciFlow.Geometry.Comparison.BallVolumeRatioBounds

/-! Dimension-only gradient bounds from actual normalized Dirichlet energy. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure

/-- The central point gradient coefficient includes the radius-four volume loss. -/
def constantPoissonCenterGradientBound (n : ℕ) : ℝ :=
  constantPoissonMoserBound n * (Real.exp ((n - 1 : ℕ) : ℝ) * 4 ^ n)

/-- The central gradient coefficient is positive. -/
theorem constantPoissonCenterGradientBound_pos (n : ℕ) :
    0 < constantPoissonCenterGradientBound n := by
  have hC := constantPoissonMoserBound_pos n
  unfold constantPoissonCenterGradientBound
  positivity

/-- The interior coefficient includes the change of averaging center. -/
def constantPoissonGradientBound (n : ℕ) : ℝ :=
  constantPoissonCenterGradientBound n * (Real.exp (2 * ((n - 1 : ℕ) : ℝ)) * 3 ^ n)

/-- Positivity of the interior gradient coefficient. -/
theorem constantPoissonGradientBound_pos (n : ℕ) : 0 < constantPoissonGradientBound n := by
  have hC := constantPoissonCenterGradientBound_pos n
  unfold constantPoissonGradientBound
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At the center of an actual Ricci-controlled ball, a locally smooth
constant-Laplacian function has gradient bounded by its normalized energy. -/
theorem normGradSq_center_le_average_of_constant_laplacian
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o R))
    (c : ℝ) (hΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g u x = c)
    (hGi : IntegrableOn (normGradSqFun g u) (riemannianBallOf g o R)
      (riemannianVolumeMeasure I M g)) :
    normGradSqFun g u o ≤ constantPoissonCenterGradientBound (Module.finrank ℝ E) *
      ∫ x, normGradSqFun g u x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R] := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let Q := riemannianBallOf g o (R / 4)
  let K := riemannianClosedBallOf g o (R / 4)
  let n := Module.finrank ℝ E
  have hN : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by dsimp only [n]; omega), Nat.cast_one]
  have hN0 : 0 ≤ (n : ℝ) - 1 := by rw [← hN]; positivity
  have hdR : (δ * R) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hδ hR.le]
  have hcoef : -((n - 1 : ℕ) : ℝ) / (R / 2) ^ 2 ≤ -((n : ℝ) - 1) * δ ^ 2 := by
    rw [hN, div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < R / 2))]
    nlinarith only [mul_nonneg hN0 (show 0 ≤ 4 - δ ^ 2 * R ^ 2 by nlinarith only [hdR])]
  have hlocal : ricciBoundedBelowOn g (riemannianBallOf g o (2 * (R / 2)))
      (-((n - 1 : ℕ) : ℝ) / (R / 2) ^ 2) := by
    intro x _ v
    exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg g x v)).trans (hRic x v)
  have htwo : 2 * (R / 2) = R := by ring
  have hquarter : (R / 2) / 2 = R / 4 := by ring
  have hb := normGradSq_center_le_of_scaledRicci_constant_laplacian g hg hn o
    (by positivity : 0 < R / 2) hlocal (by simpa only [htwo] using hu) c
    (by simpa only [htwo] using hΔ)
  rw [hquarter] at hb
  have hKΩ : K ⊆ Ω := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  have hmono := setIntegral_mono_set hGi (Eventually.of_forall (normGradSqFun_nonneg g u))
    (Eventually.of_forall hKΩ)
  have hmQ := riemannianBall_volume_ne_zero_ne_top g hg o (by positivity : 0 < R / 4)
  have hmΩ := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hQ0 : 0 < μ.real Q := ENNReal.toReal_pos hmQ.1 hmQ.2
  have hΩ0 : 0 < μ.real Ω := ENNReal.toReal_pos hmΩ.1 hmΩ.2
  have hvol := ball_volume_ratio_le_of_curvature_scale g hg hδ hRic o
    (by positivity : 0 < R / 4) (by linarith : R / 4 ≤ R) hscale
  have hr : R / (R / 4) = 4 := by field_simp
  rw [hr] at hvol
  have hJ0 : 0 ≤ (μ.real Ω)⁻¹ * ∫ x in Ω, normGradSqFun g u x ∂μ :=
    mul_nonneg (inv_nonneg.mpr hΩ0.le) (integral_nonneg (normGradSqFun_nonneg g u))
  have hnorm : (∫ x in Ω, normGradSqFun g u x ∂μ) / μ.real Q =
      (μ.real Ω / μ.real Q) * ((μ.real Ω)⁻¹ * ∫ x in Ω, normGradSqFun g u x ∂μ) := by
    field_simp
  calc
    _ ≤ constantPoissonMoserBound n * ((∫ x in Ω, normGradSqFun g u x ∂μ) / μ.real Q) :=
      hb.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmono hQ0.le)
        (constantPoissonMoserBound_pos n).le)
    _ ≤ constantPoissonMoserBound n * ((Real.exp ((n - 1 : ℕ) : ℝ) * 4 ^ n) *
        ((μ.real Ω)⁻¹ * ∫ x in Ω, normGradSqFun g u x ∂μ)) := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvol hJ0)
        (constantPoissonMoserBound_pos n).le
    _ = _ := by
      simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      dsimp only [constantPoissonCenterGradientBound, μ, Ω, Measure.real, n]
      ring

/-- Every point in the half ball satisfies the same dimension-only gradient
bound in terms of the original ball's normalized gradient energy. -/
theorem normGradSq_halfBall_le_average_of_constant_laplacian
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o R))
    (c : ℝ) (hΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g u x = c)
    (hGi : IntegrableOn (normGradSqFun g u) (riemannianBallOf g o R)
      (riemannianVolumeMeasure I M g))
    {x : M} (hx : x ∈ riemannianBallOf g o (R / 2)) :
    normGradSqFun g u x ≤ constantPoissonGradientBound (Module.finrank ℝ E) *
      ∫ y, normGradSqFun g u y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R] := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let B := riemannianBallOf g x (R / 2)
  let n := Module.finrank ℝ E
  have hsub : B ⊆ Ω := by
    intro y hy
    have ht := (riemannianEDistOf_triangle g o x y).trans_lt (ENNReal.add_lt_add hx hy)
    change riemannianEDistOf g o y < ENNReal.ofReal R
    have heq : ENNReal.ofReal (R / 2) + ENNReal.ofReal (R / 2) = ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ R / 2) (by positivity)]
      congr 1
      ring
    exact ht.trans_eq heq
  have hhalf : δ * (R / 2) ≤ 1 := by nlinarith [mul_nonneg hδ hR.le]
  have hc := normGradSq_center_le_average_of_constant_laplacian g hg hn x hδ
    (by positivity : 0 < R / 2) hhalf hRic (hu.mono hsub) c
    (fun y hy => hΔ y (hsub hy)) (hGi.mono_set hsub)
  have hdist : riemannianEDistOf g x o ≤ ENNReal.ofReal (R / 2) := by
    rw [riemannianEDistOf_comm]
    exact hx.le
  have hm := moving_ball_volume_le_scaledRicci_power g hg hδ hRic x o
    (d := R / 2) (r := R / 2) (R := R) (by positivity) (by positivity) hR.le hdist
    (by linarith)
  have hBmass := riemannianBall_volume_ne_zero_ne_top g hg x (by positivity : 0 < R / 2)
  have hΩmass := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hFi : Integrable (normGradSqFun g u) μ[|Ω] := by
    unfold ProbabilityTheory.cond
    exact hGi.smul_measure (by simpa using hΩmass.1)
  have hD0 : 0 ≤ Real.exp (δ * ((n : ℝ) - 1) * (R / 2 + R)) *
      ((R / 2 + R) / (R / 2)) ^ n := by positivity
  have havg := ProbabilityTheory.integral_cond_le_of_mass_le hsub hBmass.1 hBmass.2 hΩmass.2
    hD0 hm (normGradSqFun g u) (normGradSqFun_nonneg g u) hFi
    (le_refl (∫ y, normGradSqFun g u y ∂μ[|Ω]))
  have hr : (R / 2 + R) / (R / 2) = 3 := by
    field_simp
    ring
  have hn1 : 1 ≤ n := by dsimp only [n]; omega
  have hN : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hN0 : 0 ≤ (n : ℝ) - 1 := by rw [← hN]; positivity
  have hexp : δ * ((n : ℝ) - 1) * (R / 2 + R) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
    rw [hN]
    nlinarith only [mul_le_mul_of_nonneg_right hscale hN0, hN0]
  have hcoef : Real.exp (δ * ((n : ℝ) - 1) * (R / 2 + R)) *
      ((R / 2 + R) / (R / 2)) ^ n ≤ Real.exp (2 * ((n - 1 : ℕ) : ℝ)) * 3 ^ n := by
    rw [hr]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by positivity)
  have hI0 : 0 ≤ ∫ y, normGradSqFun g u y ∂μ[|Ω] :=
    integral_nonneg (normGradSqFun_nonneg g u)
  have hfinal := hc.trans (mul_le_mul_of_nonneg_left
    (havg.trans (mul_le_mul_of_nonneg_right hcoef hI0))
    (constantPoissonCenterGradientBound_pos n).le)
  dsimp only [constantPoissonGradientBound, μ, Ω, n]
  convert hfinal using 1
  ring

end RicciFlow.Analysis.Elliptic

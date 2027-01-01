/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.ConstantPoissonGradient
import RicciFlow.Geometry.Comparison.MovingBallAverages

/-! Gradient estimates on the three-quarter ball with an explicit recentering loss. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure

/-- The center estimate with the radius-seven moving-ball volume factor. -/
def interiorPoissonGradientBound (n : ℕ) : ℝ :=
  constantPoissonCenterGradientBound n * (Real.exp (7 * ((n - 1 : ℕ) : ℝ)) * 7 ^ n)

/-- Positivity of the three-quarter-ball gradient coefficient. -/
theorem interiorPoissonGradientBound_pos (n : ℕ) : 0 < interiorPoissonGradientBound n := by
  have hC := constantPoissonCenterGradientBound_pos n
  unfold interiorPoissonGradientBound
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A constant-Laplacian function on `B_(4R)` has its actual squared gradient
controlled throughout `B_(3R)` by the normalized energy on the original ball. -/
theorem normGradSq_threeQuarterBall_le_average_of_constant_laplacian
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (4 * R)))
    (c : ℝ) (hΔ : ∀ x ∈ riemannianBallOf g o (4 * R),
      laplacian (LeviCivita g) g u x = c)
    (hGi : IntegrableOn (normGradSqFun g u) (riemannianBallOf g o (4 * R))
      (riemannianVolumeMeasure I M g))
    {x : M} (hx : x ∈ riemannianBallOf g o (3 * R)) :
    normGradSqFun g u x ≤ interiorPoissonGradientBound (Module.finrank ℝ E) *
      ∫ y, normGradSqFun g u y
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (4 * R)] := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o (4 * R)
  let B := riemannianBallOf g x R
  let n := Module.finrank ℝ E
  have hsub : B ⊆ Ω := by
    intro y hy
    have ht := (riemannianEDistOf_triangle g o x y).trans_lt (ENNReal.add_lt_add hx hy)
    change riemannianEDistOf g o y < ENNReal.ofReal (4 * R)
    have heq : ENNReal.ofReal (3 * R) + ENNReal.ofReal R = ENNReal.ofReal (4 * R) := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 3 * R) hR.le]
      congr 1
      ring
    exact ht.trans_eq heq
  have hc := normGradSq_center_le_average_of_constant_laplacian g hg hn x hδ hR hscale
    hRic (hu.mono hsub) c (fun y hy => hΔ y (hsub hy)) (hGi.mono_set hsub)
  have hdist : riemannianEDistOf g x o ≤ ENNReal.ofReal (3 * R) := by
    rw [riemannianEDistOf_comm]
    exact hx.le
  have hm := moving_ball_volume_le_scaledRicci_power g hg hδ hRic x o
    (d := 3 * R) (r := R) (R := 4 * R) (by positivity) hR (by positivity) hdist
    (by linarith)
  have hBmass := riemannianBall_volume_ne_zero_ne_top g hg x hR
  have hΩmass := riemannianBall_volume_ne_zero_ne_top g hg o (by positivity : 0 < 4 * R)
  have hFi : Integrable (normGradSqFun g u) μ[|Ω] := by
    unfold ProbabilityTheory.cond
    exact hGi.smul_measure (by simpa using hΩmass.1)
  have hD0 : 0 ≤ Real.exp (δ * ((n : ℝ) - 1) * (3 * R + 4 * R)) *
      ((3 * R + 4 * R) / R) ^ n := by positivity
  have havg := ProbabilityTheory.integral_cond_le_of_mass_le hsub hBmass.1 hBmass.2 hΩmass.2
    hD0 hm (normGradSqFun g u) (normGradSqFun_nonneg g u) hFi
    (le_refl (∫ y, normGradSqFun g u y ∂μ[|Ω]))
  have hr : (3 * R + 4 * R) / R = 7 := by
    field_simp
    ring
  have hn1 : 1 ≤ n := by dsimp only [n]; omega
  have hN : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hN0 : 0 ≤ (n : ℝ) - 1 := by rw [← hN]; positivity
  have hexp : δ * ((n : ℝ) - 1) * (3 * R + 4 * R) ≤ 7 * ((n - 1 : ℕ) : ℝ) := by
    rw [hN]
    nlinarith only [mul_le_mul_of_nonneg_right hscale hN0]
  have hcoef : Real.exp (δ * ((n : ℝ) - 1) * (3 * R + 4 * R)) *
      ((3 * R + 4 * R) / R) ^ n ≤ Real.exp (7 * ((n - 1 : ℕ) : ℝ)) * 7 ^ n := by
    rw [hr]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by positivity)
  have hI0 : 0 ≤ ∫ y, normGradSqFun g u y ∂μ[|Ω] :=
    integral_nonneg (normGradSqFun_nonneg g u)
  have hfinal := hc.trans (mul_le_mul_of_nonneg_left
    (havg.trans (mul_le_mul_of_nonneg_right hcoef hI0))
    (constantPoissonCenterGradientBound_pos n).le)
  dsimp only [interiorPoissonGradientBound, μ, Ω, n]
  convert hfinal using 1
  ring

end RicciFlow.Analysis.Elliptic

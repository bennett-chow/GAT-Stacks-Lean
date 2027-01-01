/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.FamilyComparison

/-! Comparison at arbitrary nested radii with ratio at most two. -/

noncomputable section
open Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same dimensional volume loss applies to arbitrary nested radii with
ratio at most two and larger radius at most one. -/
theorem comparable_ball_volume_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {κ r R : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    (p : M) (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 1) (hcomp : R ≤ 2 * r) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p R) ≤
      ENNReal.ofReal (adjacentBallVolumeLoss (Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  have hm := ball_volume_le_scaledRicci_power g hg hκ hRic p hr hrR
  apply hm.trans
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  unfold adjacentBallVolumeLoss
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hnR : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast hn)
  have hscale : κ * R ≤ 1 := by
    have hR0 : 0 ≤ R := hr.le.trans hrR
    nlinarith [mul_le_mul_of_nonneg_right hκ1 hR0]
  have hexp : Real.exp (κ * ((Module.finrank ℝ E : ℝ) - 1) * R) ≤
      Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_sub hn, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right hscale hnR]
  apply mul_le_mul hexp _ (pow_nonneg (div_nonneg (hr.le.trans hrR) hr.le) _) (by positivity)
  apply pow_le_pow_left₀ (div_nonneg (hr.le.trans hrR) hr.le)
  exact (div_le_iff₀ hr).mpr (by linarith)

/-- Uniform comparison for any two valid family radii with ratio at most two,
including the final nondyadic interval in an arbitrary-scale chain. -/
theorem PositiveNormalizedSplittingFamily.norm_comparable_transitions
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ ρ ε r R : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p ρ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hρr : ρ ≤ r) (hrR : r ≤ R)
    (hR : R ≤ 1) (hcomp : R ≤ 2 * r)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (adjacentBallVolumeLoss (Module.finrank ℝ E) * ε) ≤ 1 / 2) :
    ‖F.matrix r * (F.matrix R)⁻¹ - 1‖ ≤
      adjacentTransitionConstant (Module.finrank ℝ E) * ε ∧
    ‖F.matrix R * (F.matrix r)⁻¹ - 1‖ ≤
      adjacentTransitionConstant (Module.finrank ℝ E) * ε := by
  have hr := F.radius_pos.trans_le hρr
  have hr1 := hrR.trans hR
  have hρR := hρr.trans hrR
  let D := adjacentBallVolumeLoss (Module.finrank ℝ E)
  have hD : 0 < D := adjacentBallVolumeLoss_pos _
  have hDε : 0 ≤ D * ε := mul_nonneg hD.le F.tolerance_pos.le
  have hsmallk : (k : ℝ) * (D * ε) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hDε).trans hsmall
  have hm := comparable_ball_volume_le g hg hκ hκ1 hRic p hr hrR hR hcomp
  obtain ⟨hAB, hBA⟩ := h.norm_transitions_of_buffered_splittings hg hrR
    (by linarith : R < 2) (F.lower r hρr hr1) (F.lower R hρR hR)
    (F.positive_diagonal r hρr hr1) (F.positive_diagonal R hρR hR)
    (F.splitting r hρr hr1) (F.splitting R hρR hR) hsmallk hm
  have hc : gramTransitionConstant k * (D * ε) ≤
      adjacentTransitionConstant (Module.finrank ℝ E) * ε := by
    unfold adjacentTransitionConstant
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (gramTransitionConstant_mono hkn) hDε
  exact ⟨hAB.trans hc, hBA.trans hc⟩

end CheegerJiangNaber

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.Restriction
import RicciFlow.Geometry.Comparison.MovingBallAverages

/-! A uniform tolerance for restricting a splitting map to a fixed positive
range of scales. This handles a finite coarse prefix without heat normalization. -/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure

/-- An explicit relative-volume loss on radii between `ρ` and `R`, under
the lower Ricci bound `-(n-1)`. -/
def fixedScaleVolumeLoss (n : ℕ) (ρ R : ℝ) : ℝ :=
  Real.exp (((n : ℝ) - 1) * R) * (R / ρ) ^ n

theorem fixedScaleVolumeLoss_pos (n : ℕ) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    0 < fixedScaleVolumeLoss n ρ R := by
  unfold fixedScaleVolumeLoss
  positivity

/-- The tolerance depends only on the dimension, the two fixed scales and
the requested output tolerance. -/
def fixedScaleSplittingTolerance (n : ℕ) (ρ R ε : ℝ) : ℝ :=
  ε / (2 * (fixedScaleVolumeLoss n ρ R + 1))

theorem fixedScaleSplittingTolerance_pos (n : ℕ) {ρ R ε : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hε : 0 < ε) :
    0 < fixedScaleSplittingTolerance n ρ R ε := by
  have := fixedScaleVolumeLoss_pos n hρ hR
  unfold fixedScaleSplittingTolerance
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A sufficiently accurate original splitting remains an epsilon splitting at
every radius in a fixed interval bounded away from zero. No entropy hypothesis,
matrix normalization or noncollapse lower bound is needed. -/
theorem IsHarmonicSplittingOnBall.on_fixed_scale_interval
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1)))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {ρ r R δ ε : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R δ)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hrR : r ≤ R) (hε : 0 < ε)
    (hδ : δ ≤ fixedScaleSplittingTolerance (Module.finrank ℝ E) ρ R ε) :
    IsHarmonicSplittingOnBall g u p r ε := by
  let D := fixedScaleVolumeLoss (Module.finrank ℝ E) ρ R
  have hD : 0 < D := fixedScaleVolumeLoss_pos _ hρ h.radius_pos
  have hδbound : δ * (2 * (D + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp hδ
  have hprod : 0 ≤ D * δ := mul_nonneg hD.le h.tolerance_pos.le
  have hδε : δ ≤ ε := by nlinarith [h.tolerance_pos]
  have hsmall : D * δ < ε := by nlinarith [h.tolerance_pos]
  have hr := hρ.trans_le hρr
  have hmass := ball_volume_le_scaledRicci_power g hg (δ := 1) zero_le_one
    (by simpa using hRic) p hr hrR
  have hratio : Real.exp (((Module.finrank ℝ E : ℝ) - 1) * R) *
      (R / r) ^ Module.finrank ℝ E ≤ D := by
    dsimp [D, fixedScaleVolumeLoss]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply pow_le_pow_left₀ (div_nonneg h.radius_pos.le hr.le)
    exact div_le_div_of_nonneg_left h.radius_pos.le hρ hρr
  have hm := riemannianBall_volume_ne_zero_ne_top g hg p hr
  apply h.of_subset_of_mass_le hr hrR hε hδε hD.le hsmall
    (riemannianBallOf_mono g p hrR) hm.1 hm.2
  simp only [one_mul] at hmass
  exact hmass.trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hratio) le_rfl)

end CheegerJiangNaber

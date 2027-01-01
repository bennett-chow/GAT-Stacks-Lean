/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.FixedScales
import RicciFlow.Geometry.Comparison.BallInclusions

/-! Restriction of the same harmonic splitting map to a nearby smaller ball. -/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A sufficiently accurate original splitting remains an epsilon splitting
on a nearby smaller ball. The actual Ricci comparison proves the relative
volume loss; all coordinates and the joint differential are preserved. -/
theorem IsHarmonicSplittingOnBall.on_nearby_ball
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1)))
    {k : ℕ} {u : Fin k → M → ℝ} {o x : M} {d r R δ ε : ℝ}
    (h : IsHarmonicSplittingOnBall g u o R δ)
    (hd : 0 ≤ d) (hr : 0 < r) (hbudget : d + r ≤ R)
    (hdist : riemannianEDistOf g x o ≤ ENNReal.ofReal d) (hε : 0 < ε)
    (hδ : δ ≤ fixedScaleSplittingTolerance (Module.finrank ℝ E) r (d + R) ε) :
    IsHarmonicSplittingOnBall g u x r ε := by
  have hR : 0 < d + R := add_pos_of_nonneg_of_pos hd h.radius_pos
  let D := fixedScaleVolumeLoss (Module.finrank ℝ E) r (d + R)
  have hD : 0 < D := fixedScaleVolumeLoss_pos _ hr hR
  have hδbound : δ * (2 * (D + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp hδ
  have hprod : 0 ≤ D * δ := mul_nonneg hD.le h.tolerance_pos.le
  have hδε : δ ≤ ε := by nlinarith [h.tolerance_pos]
  have hsmall : D * δ < ε := by nlinarith [h.tolerance_pos]
  have hm := riemannianBall_volume_ne_zero_ne_top g hg x hr
  apply h.of_subset_of_mass_le hr (by linarith) hε hδε hD.le hsmall
    (riemannianBallOf_subset_of_edist_add_radius_le g hd hr.le hdist hbudget) hm.1 hm.2
  have hh := moving_ball_volume_le_scaledRicci_power g hg (δ := 1) zero_le_one
    (by simpa using hRic) x o hd hr h.radius_pos.le hdist (by linarith : r ≤ d + R)
  simpa only [one_mul, D, fixedScaleVolumeLoss] using hh

end CheegerJiangNaber

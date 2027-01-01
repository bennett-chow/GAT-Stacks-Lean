/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.VolumeScales.GeometryBound

/-!
# Recentered lower volume growth in dimension four

This is the volume consequence used in (8.80), with the explicit lower
constant obtained from the unit-ball noncollapse and the Ricci bound.
-/

noncomputable section
open Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open BonnetMyers
open DifferentialGeometry.Integral.Measure

private theorem modelVolume_euclidean_le_neg (n : ℕ) {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    modelVolume 0 n r ≤ modelVolume (-δ) n r := by
  rw [modelVolume_eq_hypRadVol_of_nonpos 0 n r le_rfl,
    modelVolume_eq_hypRadVol_of_nonpos (-δ) n r (neg_nonpos.mpr hδ)]
  simp only [neg_zero, Real.sqrt_zero, neg_neg]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Nat.cast_nonneg _) (euclideanUnitBallVolume_pos n).le)
  rw [hyperbolicRadialVolume, hyperbolicRadialVolume]
  apply intervalIntegral.integral_mono_on hr
    ((hyperbolicDen_continuous 0 _).intervalIntegrable _ _)
    ((hyperbolicDen_continuous _ _).intervalIntegrable _ _)
  intro t ht
  change hyperbolicSn 0 t ^ (n - 1) ≤ hyperbolicSn (Real.sqrt δ) t ^ (n - 1)
  rw [show hyperbolicSn 0 t = t by simp [hyperbolicSn]]
  exact pow_le_pow_left₀ ht.1 (hyperbolicSn_ge_self (Real.sqrt_nonneg δ) ht.1) (n - 1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Four-dimensional noncollapse transfers to all balls of radius r ≤ 3 centered
in B₂(p), with an explicit constant uniform over curvature parameters δ ≤ D. -/
theorem volume_real_recentered_four_lower (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 4)
    {δ D v : ℝ} (hδ : 0 ≤ δ) (hD : δ ≤ D) (hv : 0 < v)
    (hRic : RicciBoundedBelow g (-3 * δ)) (p : M)
    (hnc : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
    {x : M} (hx : x ∈ riemannianBallOf g p 2) {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    v * r ^ 4 / (3 ^ 4 * Real.exp (Real.sqrt D * 9)) ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let A := (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r)
  let B := modelVolume (-δ) 4 r
  let unitVol := euclideanUnitBallVolume 4
  let C := (3 : ℝ) ^ 4 * Real.exp (Real.sqrt D * 9)
  have hunitVol : 0 < unitVol := euclideanUnitBallVolume_pos _
  have hC : 0 < C := by dsimp [C]; positivity
  have hA : 0 < A := riemannianBall_volume_real_pos g hg x hr
  have hB : 0 < B := modelVolume_pos (by norm_num) hr
    ⟨hr.le, fun h => (not_lt_of_ge (neg_nonpos.mpr hδ) h).elim⟩
  have hl := logVolumeRatio_le_of_recenter g hg hn hδ hD hv hRic p hnc hx hr hr3
  rw [logVolumeRatio, hn, ← Real.log_inv, inv_div, mul_assoc] at hl
  have hrat : B / A ≤ unitVol * C / v := (Real.log_le_log_iff (div_pos hB hA)
    (div_pos (mul_pos hunitVol hC) hv)).mp hl
  have hEu : unitVol * r ^ 4 ≤ B := by
    simpa only [unitVol, B, modelVolume_zero 4 r (by norm_num)] using
      modelVolume_euclidean_le_neg 4 hδ hr.le
  have hbudget := (div_le_div_iff₀ hA hv).mp hrat
  apply (div_le_iff₀ hC).mpr
  apply (le_of_mul_le_mul_left (a := unitVol) _ hunitVol)
  calc
    _ = (unitVol * r ^ 4) * v := by ring
    _ ≤ B * v := mul_le_mul_of_nonneg_right hEu hv.le
    _ ≤ unitVol * C * A := hbudget
    _ = _ := by ring

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

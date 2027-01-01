/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialRatios
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.ShiftedBallComparison

/-! Uniform relative lower volume of all small balls with center in one observation ball. -/
noncomputable section

open Manifold Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩


/-- Small balls at moving centers have a uniform positive share of the reference
volume at shrinking scales, including sequences with collapsing total volume. -/
theorem eventually_shifted_ball_relative_volume (hn : 1 ≤ n)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (o : ∀ i, M i)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝 0))
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ ≤ 2 * R) :
    ∃ κ > (0 : ℝ), ∀ᶠ i in atTop, ∀ z ∈ riemannianBallOf (g i) (o i) (t i * R),
      let μ := riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      κ * μ.real (riemannianBallOf (g i) (o i) (t i * (2 * R))) ≤
        μ.real (riemannianBallOf (g i) z (t i * ρ)) := by
  let B := modelVolume (-1) n
  let V := hyperbolicRadialVolume 1 (n - 1)
  let J := fun i => (V (t i * (2*R)) / V (t i * R)) * (V (t i * (2*R)) / V (t i * ρ))
  let K := ((2*R)/R)^n * ((2*R)/ρ)^n + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
  have hratio (u v : ℝ) : B u / B v = V u / V v := by
    have hB (x : ℝ) : B x = (n : ℝ) * euclideanUnitBallVolume n * V x := by
      simpa only [B, V, one_pow] using modelVolume_neg_sq 1 n x zero_le_one
    rw [hB, hB, mul_div_mul_left]
    exact mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (euclideanUnitBallVolume_pos n).ne'
  have H₁ := tendsto_modelVolume_ratio_at_shrinking_scales hn hR (show 0 ≤ 2*R by positivity)
    (Eventually.of_forall ht) htlim
  have H₂ := tendsto_modelVolume_ratio_at_shrinking_scales hn hρ (show 0 ≤ 2*R by positivity)
    (Eventually.of_forall ht) htlim
  change Tendsto (fun i => B _ / B _) _ _ at H₁ H₂
  simp only [hratio] at H₁ H₂
  have hj := (H₁.mul H₂).eventually_le_const (show ((2*R)/R)^n * ((2*R)/ρ)^n < K by
    dsimp [K]; linarith)
  filter_upwards [hj] with i hi
  change J i ≤ K at hi
  intro z hz μ
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using (show n ≠ 0 by omega)⟩
  have hr := mul_pos (ht i) hR
  have hclosed : z ∈ riemannianClosedBallOf (g i) (o i) (t i * R) :=
    (show riemannianEDistOf (g i) (o i) z < ENNReal.ofReal _ from hz).le
  have hb := riemannianBall_volume_le_shifted_hyperbolic_ratio (g i) (hg i) (o i)
    (q := 1) zero_le_one hr (R := t i * (2*R)) (by nlinarith)
    (mul_pos (ht i) hρ) (by nlinarith [mul_le_mul_of_nonneg_left hρR (ht i).le])
    (ricciBoundedBelowOn_of_global (by simpa using hRic i)) hclosed
  simp only [finrank_euclideanSpace_fin, show 2 * (t i * R) = t i * (2*R) by ring] at hb
  change μ _ ≤ ENNReal.ofReal (J i) * μ _ at hb
  have hpos := riemannianBall_volume_real_pos (g i) (hg i) z (mul_pos (ht i) hρ)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.toReal_pos_iff.mp hpos).2.ne) hb
  have hJ : 0 ≤ J i := by
    dsimp [J, V]
    apply mul_nonneg <;> apply div_nonneg <;>
      exact (hyperbolicRadialVolume_pos zero_le_one (by positivity [ht i])).le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ] at hreal
  rw [inv_mul_le_iff₀ hK]
  exact hreal.trans (mul_le_mul_of_nonneg_right hi hpos.le)

end DifferentialGeometry

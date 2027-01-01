/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PinchedProfile

/-! The original pinched sequence has exterior points at every fixed relative distance. -/

noncomputable section

open Manifold MeasureTheory Filter Set
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open BonnetMyers DifferentialGeometry.Integral.Measure

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- For every fixed multiple of the shrinking scale, the original manifold eventually
contains a point at least this far from the center. This also applies to compact sources. -/
theorem eventually_exists_distant_point_of_pinched_window (hn : 1 ≤ n)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (x : ∀ i, M i)
    {t L δ : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hδlim : Tendsto δ atTop (𝓝 0))
    (hpin : ∀ i, logVolumeRatio (g i) 1 (x i) (L i * t i) -
      logVolumeRatio (g i) 1 (x i) (t i / L i) ≤ δ i)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i in atTop, ∃ y : M i, t i * R ≤ (riemannianEDistOf (g i) (x i) y).toReal := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using Nat.ne_of_gt hn⟩
  have H := tendsto_ball_volume_ratio_of_pinched_window M hn g hg hRic x ht htlim hL hδlim hpin
    hR (show 0 < 2 * R by positivity)
  have hgt : (1 : ℝ) < ((2 * R) / R) ^ n := by
    rw [mul_div_cancel_right₀ _ hR.ne']
    exact one_lt_pow₀ (by norm_num) (by omega)
  filter_upwards [H.eventually (lt_mem_nhds hgt)] with i hi
  by_contra! hall
  have h₁ : riemannianBallOf (g i) (x i) (t i * R) = univ := by
    apply eq_univ_of_forall
    intro y
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr (hall y)
  have h₂ : riemannianBallOf (g i) (x i) (t i * (2 * R)) = univ := by
    apply eq_univ_of_forall
    intro y
    apply riemannianBallOf_mono (g i) (x i) (r := t i * R) _ (h₁.symm ▸ mem_univ y)
    exact mul_le_mul_of_nonneg_left (by linarith) (ht i).le
  have hv := riemannianBall_volume_real_pos (g i) (hg i) (x i) (mul_pos (ht i) hR)
  rw [h₁] at hv
  change 1 < _ / _ at hi
  rw [h₁, h₂, div_self hv.ne'] at hi
  exact (lt_irrefl 1) hi

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedTimeGauge
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedDistance

/-! # Capped endpoint distances and their common good time sets -/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Bamler.MetricFlow
open scoped Topology
namespace BryantBlueprint
universe u

/-- For widely separated samples, a capped distance test is constant on
uniform balls about both endpoints and realizes the full prescribed cap. -/
theorem exists_capped_lipschitz_endpoint_test {X : Type*} [PseudoMetricSpace X]
    (p q : X) {a : ℝ} (ha : 0 ≤ a) (hpq : 2 * a ≤ dist p q) :
    ∃ U : X → ℝ, LipschitzWith 1 U ∧ (∀ z, U z ∈ Icc 0 a) ∧
      EqOn U (fun _ => 0) (Metric.closedBall p (a / 2)) ∧
      EqOn U (fun _ => a) (Metric.closedBall q (a / 2)) := by
  let U := fun z => min a (max 0 (dist z p - a / 2))
  have hd : LipschitzWith 1 (fun z : X => dist z p - a / 2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul] using
      abs_dist_sub_le x y p
  refine ⟨U,(hd.const_max 0).const_min a,fun z => ⟨le_min ha (le_max_left _ _), min_le_left _ _⟩,
    ?_,?_⟩
  · intro z hz
    dsimp only [U]
    rw [max_eq_left (sub_nonpos.mpr hz), min_eq_right ha]
  · intro z hz
    apply min_eq_left
    apply le_max_of_le_right
    have h := dist_triangle p z q
    rw [dist_comm p z] at h
    change dist z q ≤ a / 2 at hz
    linarith

/-- One bounded norming test with accuracy at both endpoint rows gives the
backward one-sided metric distortion, with no temporal continuity of the
endpoint distance assumed. -/
theorem capped_dist_le_of_heat_endpoint_errors {I : Set ℝ} (F : MetricFlow.{u} I)
    (s t : I) (hst : s < t) (a b : F.Slice s) (p q : F.Slice t)
    (U : F.Slice s → ℝ) (hU : LipschitzWith 1 U)
    (hi : ∀ y, Integrable U (F.kernel s t hst.le y)) (A e₁ e₂ : ℝ)
    (hn : min (dist a b) A ≤ U b - U a)
    (hp : (∫ z, U z ∂F.kernel s t hst.le p) ≤ U a + e₁)
    (hq : U b - e₂ ≤ ∫ z, U z ∂F.kernel s t hst.le q)
    (he : 0 ≤ e₁ + e₂) :
    min (dist a b) A ≤ min (dist p q) A + (e₁ + e₂) := by
  have h := (F.lipschitzWith_heat_of_pos s t hst zero_lt_one U hU hi).dist_le_mul q p
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm q p] at h
  rcases le_total (dist p q) A with hl | hl
  · rw [min_eq_left hl]
    linarith only [(le_abs_self _).trans h, hn, hp, hq]
  · rw [min_eq_right hl]
    linarith only [min_le_right (dist a b) A, he]

/-- Differentiate the genuine uncapped distance almost everywhere where it
lies below the cap. Continuity of the truncated observation selects a
neighborhood on which the cap is inactive. -/
theorem ae_differentiableWithinAt_of_capped_distortion (h : ℝ → ℝ) (A C : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S)
    (hd : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → min (h s) A ≤ min (h t) A + C * (t - s)) :
    ∀ᵐ t ∂volume.restrict S, h t < A → DifferentiableWithinAt ℝ h S t := by
  filter_upwards [ae_differentiableWithinAt_of_backward_linear_distortion _ hS C hd]
    with t ht hlt
  have he := min_eq_left hlt.le
  have hlt' : min (h t) A < A := he.trans_lt hlt
  have hmem := ht.continuousWithinAt (Iio_mem_nhds hlt')
  refine ht.congr_of_eventuallyEq ?_ he.symm
  filter_upwards [hmem] with s hs
  apply (min_eq_left ?_).symm
  change min (h s) A < A at hs
  exact le_of_not_gt fun hgt => hs.ne (min_eq_right hgt.le)

end BryantBlueprint

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ModelEntropy

/-! # An open numerical gap for localized orbifold heat comparisons -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace BryantBlueprint.SphericalEnd

/-- The strict cone gap persists under a small fixed distortion of the squared distance
test and a small fixed excess in the reference-volume coefficient. -/
theorem exists_strict_orbifold_window_constants (m : ℕ) (hm : 2 ≤ m) :
    ∃ k > (1 : ℝ), ∃ c > (1 : ℝ) / m,
      2*k^2 + log c < 2 + (log 2 + log π / 2 - 3 / 2) := by
  let W := log 2 + log π / 2 - 3 / 2
  let z := (1 : ℝ) / m
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hz : 0 < z := div_pos zero_lt_one hm₀
  obtain ⟨hδ, _, _, _, hgap⟩ := threeCylinder_entropy_gap m hm
  have hlog : log z = -log (m : ℝ) := by simp [z]
  have hstrict : 2 * (1 + (0:ℝ))^2 + log (z + 0) < 2 + W := by
    dsimp only [W]
    rw [add_zero, add_zero, hlog]
    linarith
  have hc : ContinuousAt (fun r : ℝ => 2*(1+r)^2 + log (z+r)) 0 :=
    (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).pow 2)).add
      ((continuousAt_const.add continuousAt_id).log (by
        change z+0 ≠ 0
        simpa only [add_zero] using hz.ne'))
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*(1+r)^2 + log (z+r) < 2 + W :=
    hc.continuousWithinAt.eventually_lt_const hstrict
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, h⟩ := (hpos.and he).exists
  have hr₀ : 0 < r := hr
  exact ⟨1+r, lt_add_of_pos_right _ hr₀, z+r, lt_add_of_pos_right _ hr₀, h⟩

/-- Uniform control of the localized Gibbs upper bound over every actual window mass
above `1-Bτ` and at most one. A bounded variance and a quadratic time remainder cost
arbitrarily little as the backward time tends to zero. -/
theorem eventually_localized_entropy_lt {W k c : ℝ} (hc : 0 < c)
    (hstrict : 2 * k ^ 2 + log c < 2 + W) (B C V : ℝ) (hV : 0 ≤ V) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ p : ℝ, 1-B*τ ≤ p → p ≤ 1 → 0 < p ∧
      k^2*(2+C*τ/8)/p + log (c/p) + sqrt ((1-p)/p*V) < 2+W := by
  let z (t : ℝ) := 1-B*t
  let M (t : ℝ) := k^2*(2+C*t/8)
  have hz : Continuous z := continuous_const.sub (continuous_const.mul continuous_id)
  have hM : Continuous M := continuous_const.mul
    (continuous_const.add ((continuous_const.mul continuous_id).div_const 8))
  have h0 : z 0 = 1 := by simp [z]
  have hn : z 0 ≠ 0 := by simp [h0]
  have hcont : ContinuousAt (fun t => M t / z t + log (c / z t) +
      sqrt ((1-z t) / z t * V)) 0 :=
    ((hM.continuousAt.div hz.continuousAt hn).add
      ((continuousAt_const.div hz.continuousAt hn).log (div_ne_zero hc.ne' hn))).add
      ((((continuousAt_const.sub hz.continuousAt).div hz.continuousAt hn).mul
        continuousAt_const).sqrt)
  have hh : M 0 / z 0 + log (c / z 0) + sqrt ((1-z 0) / z 0 * V) < 2 + W := by
    simpa [M, h0, mul_comm (k^2) 2] using hstrict
  have hzpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < z t :=
    hz.continuousAt.continuousWithinAt.eventually_const_lt (by simp [h0])
  have hMpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ M t := by
    have hh' : Continuous (fun t : ℝ => 2+C*t/8) := by fun_prop
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < 2+C*t/8 :=
      hh'.continuousAt.continuousWithinAt.eventually_const_lt (by norm_num)
    filter_upwards [ht] with t ht
    exact mul_nonneg (sq_nonneg _) ht.le
  filter_upwards [hcont.continuousWithinAt.eventually_lt_const hh, hzpos, hMpos]
    with t ht hz₀ hm
  intro p hp hp₁
  have hp₀ := hz₀.trans_le hp
  refine ⟨hp₀, lt_of_le_of_lt ?_ ht⟩
  have hd := div_le_div_of_nonneg_left hm hz₀ hp
  have hl := log_le_log (div_pos hc hp₀) (div_le_div_of_nonneg_left hc.le hz₀ hp)
  have hr := div_le_div₀ (sub_nonneg.mpr (hp.trans hp₁)) (sub_le_sub_left hp 1) hz₀ hp
  exact add_le_add (add_le_add hd hl) (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hr hV))

end BryantBlueprint.SphericalEnd

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth radial projection with an exact fixed ball

A radial map `v ↦ a(|v|²) v` fixes the ball of radius `K`, maps the whole
space into the ball of radius `K + 1`, and has both its radial and tangential
differential eigenvalues in the interval `[0,1]`.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace BryantBlueprint

private theorem radial_length_profile (K : ℝ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s, 0 ≤ deriv ψ s ∧ deriv ψ s ≤ 1) ∧
      (∀ s ≤ K, ψ s = s) ∧ (∀ s ≥ K, K ≤ ψ s) ∧
      ∀ s ≥ 0, ψ s ≤ s ∧ ψ s ≤ K + 1 := by
  let β := fun s : ℝ => 1 - Real.smoothTransition (s - K)
  have hβ : ContDiff ℝ ∞ β :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hb (s : ℝ) : 0 ≤ β s ∧ β s ≤ 1 :=
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  let ψ := fun s : ℝ => K + ∫ z in K..s, β z
  have hd (s : ℝ) : HasDerivAt ψ (β s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hβ.continuous.intervalIntegrable _ _)
      hβ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hβ.continuous.continuousAt).const_add K
  have hder : deriv ψ = β := funext fun x => (hd x).deriv
  have hψ : ContDiff ℝ ∞ ψ := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt, hder ▸ hβ⟩
  have hfix (s : ℝ) (hs : s ≤ K) : ψ s = s := by
    have hi : (∫ z in K..s, β z) = ∫ _ in K..s, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      have hzK : z ≤ K := (uIcc_of_ge hs ▸ hz).2
      simp [β, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hzK)]
    simp [ψ, hi]
  have hle (s : ℝ) : ψ s ≤ s := by
    by_cases hs : s ≤ K
    · exact (hfix s hs).le
    · have h := intervalIntegral.integral_mono_on (μ := volume) (le_of_not_ge hs)
        (hβ.continuous.intervalIntegrable K s) (continuous_const.intervalIntegrable K s)
        (fun z _ => (hb z).2)
      dsimp only [ψ]
      simpa [add_comm] using add_le_add_left h K
  have hmon := monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    (fun s => hder ▸ (hb s).1)
  refine ⟨ψ, hψ, fun s => hder ▸ hb s, hfix, fun s hs => (hfix K le_rfl) ▸ hmon hs, ?_⟩
  intro s _
  refine ⟨hle s, ?_⟩
  by_cases hs : s ≤ K + 1
  · exact (hle s).trans hs
  have hin : (∫ z in K + 1..s, β z) = ∫ _ in K + 1..s, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro z hz
    have hzK : K + 1 ≤ z := (uIcc_of_le (le_of_not_ge hs) ▸ hz).1
    dsimp [β]
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  have he : ψ s = ψ (K + 1) := by
    dsimp only [ψ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hβ.continuous.intervalIntegrable K (K + 1))
      (hβ.continuous.intervalIntegrable (K + 1) s), hin]
    simp
  exact he.trans_le (hle _)

/-- Smooth radial clipping with differential norm at most one, agreeing with the
identity on the specified ball and keeping the image of its complement outside it. -/
theorem exists_smooth_radial_truncation {K : ℝ} (hK : 0 < K) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ∀ s ≥ 0,
      0 ≤ a s ∧ a s ≤ 1 ∧ 0 ≤ a s + 2 * s * deriv a s ∧
        a s + 2 * s * deriv a s ≤ 1 ∧ a s * Real.sqrt s ≤ K + 1 ∧
          (Real.sqrt s ≤ K → a s = 1) ∧ (K ≤ Real.sqrt s → K ≤ a s * Real.sqrt s) := by
  obtain ⟨ψ, hψ, hdψ, hfix, hlo, hhi⟩ := radial_length_profile K
  let a := fun s : ℝ => if 0 < s then ψ (Real.sqrt s) / Real.sqrt s else 1
  have hcore (s : ℝ) (hs : s < K ^ 2) : a =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds hs] with y hy
    dsimp only [a]
    split_ifs with hy'
    · have hrt := Real.sqrt_pos_of_pos hy'
      rw [hfix _ ((Real.sqrt_le_left hK.le).mpr (le_of_lt hy)), div_self hrt.ne']
    · rfl
  have htail (s : ℝ) (hs : 0 < s) : a =ᶠ[𝓝 s] fun y => ψ (Real.sqrt y) / Real.sqrt y := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    exact ite_eq_left hy
  have ha : ContDiff ℝ ∞ a := contDiff_iff_contDiffAt.mpr fun s => by
    by_cases hs : 0 < s
    · have hrt := Real.contDiffAt_sqrt (n := ∞) hs.ne'
      exact ((hψ.contDiffAt.comp s hrt).div hrt (Real.sqrt_pos_of_pos hs).ne').congr_of_eventuallyEq
        (htail s hs)
    · exact contDiffAt_const.congr_of_eventuallyEq (hcore s (lt_of_le_of_lt (le_of_not_gt hs)
        (sq_pos_of_pos hK)))
  refine ⟨a, ha, fun s hs => ?_⟩
  rcases eq_or_lt_of_le hs with he|hs
  · subst s
    simp [a, hK.le, hK.not_ge, show (0 : ℝ) ≤ K + 1 by linarith]
  let t := Real.sqrt s
  have ht : 0 < t := Real.sqrt_pos_of_pos hs
  have hsq : t ^ 2 = s := Real.sq_sqrt hs.le
  have hval : a s = ψ t / t := (htail s hs).eq_of_nhds
  have hmul : a s * t = ψ t := by rw [hval, div_mul_cancel₀ _ ht.ne']
  have hder : a s + 2 * s * deriv a s = deriv ψ t := by
    have hd := Real.hasDerivAt_sqrt hs.ne'
    have hdr := (((hψ.differentiable (by simp) t).hasDerivAt.comp s hd).div hd ht.ne').deriv
    rw [(htail s hs).deriv_eq, hval]
    change ψ t / t + 2 * s * deriv (fun y => ψ (Real.sqrt y) / Real.sqrt y) s = _
    change deriv (fun y => ψ (Real.sqrt y) / Real.sqrt y) s = _ at hdr
    rw [hdr, ← hsq]
    simp only [Function.comp_apply, Real.sqrt_sq ht.le]
    change ψ t / t + 2 * t ^ 2 *
      ((deriv ψ t * (1 / (2 * t)) * t - ψ t * (1 / (2 * t))) / t ^ 2) = _
    field_simp
    ring
  have hnn : 0 ≤ ψ t := by
    by_cases h : t ≤ K
    · rw [hfix _ h]
      exact ht.le
    · exact hK.le.trans (hlo _ (le_of_not_ge h))
  refine ⟨hval ▸ div_nonneg hnn ht.le, hval ▸ (div_le_one ht).mpr (hhi t ht.le).1,
    hder ▸ (hdψ t).1, hder ▸ (hdψ t).2, hmul ▸ (hhi t ht.le).2, ?_, ?_⟩
  · intro h
    rw [hval, hfix t h, div_self ht.ne']
  · intro h
    exact hmul ▸ hlo t h

end BryantBlueprint

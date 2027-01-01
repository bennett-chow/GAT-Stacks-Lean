/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Smooth contractions flattening one level

The arctangent correction fixes zero and gives a smooth 1-Lipschitz map.
As its scale tends to zero, it converges to the identity, while its derivative
converges to the indicator of the complement of the chosen level. These
explicit maps support the level-set locality argument for relaxed slopes.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace Real

def levelFlatten (a ε t : ℝ) : ℝ :=
  t - ε * arctan ((t - a) / ε) + ε * arctan (-a / ε)

def levelFlattenSlope (a ε t : ℝ) : ℝ := (t - a)^2 / (ε^2 + (t - a)^2)

theorem levelFlatten_zero (a ε : ℝ) : levelFlatten a ε 0 = 0 := by
  simp [levelFlatten]

theorem contDiff_levelFlatten (a ε : ℝ) :
    ContDiff ℝ ∞ (levelFlatten a ε) := by
  unfold levelFlatten
  exact (contDiff_id.sub (contDiff_const.mul
    (Real.contDiff_arctan.comp ((contDiff_id.sub contDiff_const).div_const ε)))).add
      contDiff_const

theorem hasDerivAt_levelFlatten (a : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (levelFlatten a ε) (levelFlattenSlope a ε t) t := by
  have ht := ((hasDerivAt_id t).sub
    (((Real.hasDerivAt_arctan ((t - a) / ε)).comp t
      (((hasDerivAt_id t).sub_const a).div_const ε)).const_mul ε)).add_const
        (ε * arctan (-a / ε))
  have hden : 0 < ε^2 + (t - a)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg _)
  have hden' : 0 < 1 + ((t - a) / ε)^2 := by positivity
  convert ht using 1
  · rfl
  · dsimp only [levelFlattenSlope]
    field_simp
    nlinarith [sq_nonneg (t - a)]

theorem levelFlattenSlope_mem_Icc (a : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    levelFlattenSlope a ε t ∈ Icc (0 : ℝ) 1 := by
  have hd : 0 < ε^2 + (t-a)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg _)
  exact ⟨div_nonneg (sq_nonneg _) hd.le,
    (div_le_one hd).mpr (le_add_of_nonneg_left (sq_nonneg ε))⟩

theorem lipschitzWith_levelFlatten (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 1 (levelFlatten a ε) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun t => (hasDerivAt_levelFlatten a hε t).differentiableAt)
  intro t
  change ‖deriv (levelFlatten a ε) t‖ ≤ (1 : ℝ)
  rw [(hasDerivAt_levelFlatten a hε t).deriv,
    Real.norm_of_nonneg (levelFlattenSlope_mem_Icc a hε t).1]
  exact (levelFlattenSlope_mem_Icc a hε t).2

theorem abs_levelFlatten_sub_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |levelFlatten a ε t - t| ≤ ε * π := by
  have hb (x : ℝ) : |arctan x| ≤ π / 2 :=
    abs_le.mpr ⟨(neg_pi_div_two_lt_arctan x).le, (arctan_lt_pi_div_two x).le⟩
  have he : levelFlatten a ε t - t = ε * (arctan (-a / ε) - arctan ((t-a)/ε)) := by
    unfold levelFlatten
    ring
  rw [he, abs_mul, abs_of_pos hε]
  apply mul_le_mul_of_nonneg_left _ hε.le
  exact (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (by ring))

theorem tendsto_levelFlatten (a t : ℝ) :
    Tendsto (fun n : ℕ => levelFlatten a (1 / (n + 1 : ℝ)) t) atTop (𝓝 t) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => abs_levelFlatten_sub_le a (by positivity) t)
  simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const π

theorem tendsto_levelFlattenSlope (a t : ℝ) :
    Tendsto (fun n : ℕ => levelFlattenSlope a (1 / (n + 1 : ℝ)) t) atTop
      (𝓝 (if t = a then 0 else 1)) := by
  split_ifs with h
  · subst t
    simpa only [levelFlattenSlope, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div] using (tendsto_const_nhds (x := (0 : ℝ)))
  · have hd : (t - a)^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h)
    have hε : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hh : Tendsto (fun n : ℕ => (t-a)^2 / ((1 / (n + 1 : ℝ))^2 + (t-a)^2))
        atTop (𝓝 ((t-a)^2 / ((0 : ℝ)^2 + (t-a)^2))) :=
      (tendsto_const_nhds (x := (t - a)^2)).div
        ((hε.pow 2).add_const ((t-a)^2)) (by simpa using hd)
    simpa only [levelFlattenSlope, Pi.div_apply, Pi.add_apply, Pi.pow_apply,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
      div_self hd] using hh

end Real

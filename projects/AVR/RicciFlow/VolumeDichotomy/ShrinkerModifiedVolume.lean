/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Real variable part of Chow–Lu–Yang modified volume monotonicity in dimension four.
Reference: GSM235, `tex/GRS-Chap-4.tex`, Theorem `Thm AVR Exists` and
`equation number 3`. The left derivative interface allows critical levels.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace RicciFlow.VolumeDichotomy

/-- A continuous function with nonpositive left derivative is decreasing. -/
theorem antitoneOn_Ici_of_hasDerivWithinAt_left {f d : ℝ → ℝ} {c : ℝ}
    (hc : ContinuousOn f (Ici c))
    (hd : ∀ t, c < t → HasDerivWithinAt f (d t) (Iic t) t)
    (hs : ∀ t, c < t → d t ≤ 0) : AntitoneOn f (Ici c) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have hcont : ContinuousOn (fun x : ℝ => -f (-x)) (Icc (-b) (-a)) := by
    apply (hc.comp continuous_neg.continuousOn ?_).neg
    intro x hx
    simp only [mem_Icc, mem_Ici] at hx ⊢
    have : c ≤ a := ha
    linarith
  have hder : ∀ x ∈ Ico (-b) (-a),
      HasDerivWithinAt (fun y : ℝ => -f (-y)) (d (-x)) (Ici x) x := by
    intro x hx
    have hcx : c < -x := by
      have : c ≤ a := ha
      linarith [hx.2]
    have hn := ((hasDerivAt_id x).neg).hasDerivWithinAt (s := Ici x)
    have hh := (hd (-x) hcx).comp x hn (by
      intro y hy
      simp only [mem_Ici, mem_Iic] at hy ⊢
      linarith)
    convert! hh.neg using 1
    simp
  have hh := image_le_of_deriv_right_le_deriv_boundary hcont hder
    (B := fun _ => -f b) (B' := fun _ => 0) (by simp) continuousOn_const
    (fun x _ => hasDerivWithinAt_const x (Ici x) (-f b))
    (fun x hx => hs (-x) (by have : c ≤ a := ha; linarith [hx.2]))
    (x := -a) (by constructor <;> linarith)
  simpa using neg_le_neg_iff.mp hh

/-- The modified ratio, with scalar integral `A` and sublevel volume `V`. -/
def shrinkerModifiedVolume (V A : ℝ → ℝ) (t : ℝ) : ℝ :=
  (t * V t - A t) / t ^ 3

/-- Equality with the usual difference of volume and scalar-integral ratios. -/
theorem shrinkerModifiedVolume_eq (V A : ℝ → ℝ) (t : ℝ) :
    shrinkerModifiedVolume V A t = V t / t ^ 2 - A t / t ^ 3 := by
  by_cases ht : t = 0
  · simp [shrinkerModifiedVolume, ht]
  · dsimp [shrinkerModifiedVolume]
    field_simp

/-- The differentiated modified volume has the expected sign above dimension-four
threshold three. Only a one-sided derivative of `t V(t) - A(t)` is required. -/
theorem shrinkerModifiedVolume_antitoneOn {V A : ℝ → ℝ}
    (hcont : ContinuousOn (fun t => t * V t - A t) (Ici 3))
    (hder : ∀ t, 3 < t → HasDerivWithinAt (fun s => s * V s - A s)
      (3 * V t - A t) (Iic t) t)
    (hA : ∀ t, 3 < t → 0 ≤ A t) :
    AntitoneOn (shrinkerModifiedVolume V A) (Ici 3) := by
  apply antitoneOn_Ici_of_hasDerivWithinAt_left
    (d := fun t => (3 - t) * A t / t ^ 4)
  · exact hcont.div (continuousOn_id.pow 3) (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
      positivity)
  · intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hh := (hder t ht).div (((hasDerivAt_id t).pow 3).hasDerivWithinAt) (pow_ne_zero 3 ht0)
    convert! hh using 1
    simp only [Pi.pow_apply, id_eq]
    field_simp [ht0]
    ring
  · intro t ht
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hA t ht)) (by positivity)

/-- The scalar integral bound makes the modified ratio nonnegative. -/
theorem shrinkerModifiedVolume_nonneg {V A : ℝ → ℝ} {t : ℝ}
    (ht : 3 ≤ t) (hV : 0 ≤ V t) (hA : A t ≤ 2 * V t) :
    0 ≤ shrinkerModifiedVolume V A t := by
  apply div_nonneg _ (by positivity)
  have : 2 * V t ≤ t * V t := mul_le_mul_of_nonneg_right (by linarith) hV
  exact sub_nonneg.mpr (hA.trans this)

/-- A nonnegative modified ratio decreasing above three has a finite nonnegative limit. -/
theorem shrinkerModifiedVolume_exists_limit {V A : ℝ → ℝ}
    (hmono : AntitoneOn (shrinkerModifiedVolume V A) (Ici 3))
    (hV : ∀ t, 3 ≤ t → 0 ≤ V t)
    (hA : ∀ t, 3 ≤ t → A t ≤ 2 * V t) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (shrinkerModifiedVolume V A) atTop (𝓝 L) := by
  let F : ℝ → ℝ := fun t => shrinkerModifiedVolume V A (max 3 t)
  have hm : Antitone F := by
    intro a b hab
    exact hmono (a := max 3 a) (b := max 3 b) (le_max_left 3 a) (le_max_left 3 b)
      (max_le_max_left 3 hab)
  have hp : ∀ t, 0 ≤ F t := fun t => shrinkerModifiedVolume_nonneg (le_max_left _ _)
    (hV _ (le_max_left _ _)) (hA _ (le_max_left _ _))
  have hb : BddBelow (range F) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hp t⟩
  have hlim := tendsto_atTop_ciInf hm hb
  refine ⟨⨅ t, F t, le_ciInf hp, ?_⟩
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
  simp [F, max_eq_right ht]

/-- The ordinary potential-sublevel ratio has the same limit as the modified ratio. -/
theorem shrinkerVolumeRatio_tendsto_of_modified {V A : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto (shrinkerModifiedVolume V A) atTop (𝓝 L))
    (hA0 : ∀ t, 3 ≤ t → 0 ≤ A t)
    (hA2 : ∀ t, 3 ≤ t → A t ≤ 2 * V t) :
    Tendsto (fun t => V t / t ^ 2) atTop (𝓝 L) := by
  have hupper : Tendsto (fun t => shrinkerModifiedVolume V A t / (1 - 2 / t))
      atTop (𝓝 L) := by
    have ht : Tendsto (fun t : ℝ => 2 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    convert hlim.div (tendsto_const_nhds.sub ht) (by norm_num : (1 : ℝ) - 0 ≠ 0) using 1
    simp only [sub_zero, div_one]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hupper
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have heq : V t / t ^ 2 = (t * V t) / t ^ 3 := by
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right (sub_le_self _ (hA0 t ht)) (by positivity)
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hp : 0 < 1 - 2 / t := by rw [sub_pos, div_lt_one ht0]; linarith
    apply (le_div_iff₀ hp).2
    apply (le_div_iff₀ (pow_pos ht0 3)).2
    have heq : (V t / t ^ 2 * (1 - 2 / t)) * t ^ 3 = (t - 2) * V t := by
      field_simp
    rw [heq]
    nlinarith [hA2 t ht]

end RicciFlow.VolumeDichotomy

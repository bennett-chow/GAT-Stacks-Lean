/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Distance directions that fill a ball

A curve with a good right derivative is enough at each point and in
each direction. The components of the map need not be smooth. The proof
uses the square of the residual norm at the minimizer, so there is no
differentiability requirement for the distance to the center.
-/

open Set Filter Topology Metric MeasureTheory
open scoped InnerProductSpace ENNReal NNReal

namespace RicciFlow.Geometry.DirectionBall

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At each point and for each target direction one may choose a new curve. -/
def Directions (F : X → E) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ w : E, ‖w‖ = 1 → ∃ (γ : ℝ → X) (v : E), γ 0 = x ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), dist (γ t) x ≤ t) ∧
    HasDerivWithinAt (F ∘ γ) v (Ici 0) 0 ∧ 1 / 2 < ⟪w, v⟫_ℝ

-- BEGIN READER residual
theorem residual {f : ℝ → E} {v y : E}
    (hd : HasDerivWithinAt f v (Ici 0) 0)
    (cost : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖y - f 0‖ ≤ ‖y - f t‖ + t / 4) :
    ⟪y - f 0, v⟫_ℝ ≤ ‖y - f 0‖ / 4 := by
  have hl := (hasDerivWithinAt_iff_tendsto_slope.mp (hd.const_sub y).norm_sq).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from fun x h =>
      ⟨mem_Ici.mpr (mem_Ioi.mp h).le, (mem_Ioi.mp h).ne'⟩))
  have h : -‖y - f 0‖ / 2 ≤ 2 * ⟪y - f 0, -v⟫_ℝ := by
    apply ge_of_tendsto hl
    filter_upwards [cost, self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field, sub_zero, le_div_iff₀ ht']
    nlinarith only [mul_le_mul_of_nonneg_left ht (norm_nonneg (y - f 0)),
      sq_nonneg (‖y - f t‖ - ‖y - f 0‖)]
  rw [inner_neg_right] at h
  linarith only [h]
-- END READER residual

-- BEGIN READER exact_at_min
theorem exact_at_min {F : X → E} {p x : X} {h : ℝ} {y : E}
    (dir : Directions F (ball p h)) (hx : x ∈ ball p h)
    (hmin : ∀ z ∈ closedBall p h,
      ‖y - F x‖ + dist x p / 4 ≤ ‖y - F z‖ + dist z p / 4) :
    F x = y := by
  by_contra hne
  have hp : 0 < ‖y - F x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hu : ‖‖y - F x‖⁻¹ • (y - F x)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  obtain ⟨γ, v, hγ, hspeed, hd, hv⟩ := dir x hx _ hu
  have hr := residual (y := y) hd (by
    rw [Function.comp_apply, hγ]
    filter_upwards [hspeed, Ioo_mem_nhdsGT (sub_pos.mpr (mem_ball.mp hx))] with t ht ht'
    have htri := dist_triangle (γ t) x p
    have hin : γ t ∈ closedBall p h := mem_closedBall.mpr (by linarith only [htri, ht, ht'.2])
    rw [Function.comp_apply]
    linarith only [htri, ht, hmin _ hin])
  rw [Function.comp_apply, hγ] at hr
  rw [real_inner_smul_left, inv_mul_eq_div, lt_div_iff₀ hp] at hv
  linarith only [hr, hv, hp]
-- END READER exact_at_min

-- BEGIN READER covers
theorem covers {F : X → E} {p : X} {h : ℝ} (hh : 0 < h)
    (hc : IsCompact (closedBall p h)) (hF : Continuous F)
    (dir : Directions F (ball p h)) :
    ball (F p) (h / 4) ⊆ F '' closedBall p h := by
  intro y hy
  have hp : p ∈ closedBall p h := mem_closedBall_self hh.le
  have hcst : Continuous (fun x => ‖y - F x‖ + dist x p / 4) :=
    (continuous_const.sub hF).norm.add ((continuous_id.dist continuous_const).div_const 4)
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn ⟨p, hp⟩ hcst.continuousOn
  have hm : ‖y - F x‖ + dist x p / 4 ≤ ‖y - F p‖ + dist p p / 4 := hmin hp
  rw [dist_self, zero_div, add_zero] at hm
  rw [mem_ball, dist_eq_norm] at hy
  have hi : x ∈ ball p h := mem_ball.mpr (by linarith only [norm_nonneg (y - F x), hm, hy])
  exact ⟨x, hx, exact_at_min dir hi (fun _ hz => hmin hz)⟩
-- END READER covers

-- BEGIN READER volume
theorem volume [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
    {F : X → E} {p : X} {h d : ℝ} {K : ℝ≥0}
    (hd : 0 ≤ d) (hh : 0 < h) (hc : IsCompact (closedBall p h))
    (hF : LipschitzWith K F) (dir : Directions F (ball p h)) :
    Measure.hausdorffMeasure d (ball (F p) (h / 4)) ≤
      (K : ℝ≥0∞) ^ d * Measure.hausdorffMeasure d (closedBall p h) := by
  exact (measure_mono (covers hh hc hF.continuous dir)).trans
    (hF.hausdorffMeasure_image_le hd _)
-- END READER volume

section Frame

abbrev Three := EuclideanSpace ℝ (Fin 3)

variable {e g : Fin 3 → E} {w : Three}

/-- This allows the minimizing directions used in first variation (g)
to differ from the initially chosen ones (e). -/
def CloseGram (e g : Fin 3 → E) : Prop :=
  ∀ i j, |⟪e i, g j⟫_ℝ - if i = j then 1 else 0| ≤ 1 / 100

noncomputable def weighted (e : Fin 3 → E) (w : Three) : E :=
  ∑ i, w i • e i

-- BEGIN READER gram_error
theorem gram_error (hw : ‖w‖ = 1) (he : CloseGram e g) :
    |⟪weighted e w, weighted g w⟫_ℝ - 1| ≤ 9 / 100 := by
  have hwi (i : Fin 3) : |w i| ≤ 1 := by
    simpa [Real.norm_eq_abs, hw] using PiLp.norm_apply_le w i
  have per (i j : Fin 3) :
      |w i * (w j * (⟪e i, g j⟫_ℝ - if i = j then 1 else 0))| ≤ 1 / 100 := by
    rw [abs_mul, abs_mul]
    have k := mul_le_mul (hwi j) (he i j) (abs_nonneg _) zero_le_one
    simpa using mul_le_mul (hwi i) k (by positivity) zero_le_one
  have diag :
      (∑ i, w i * ∑ j, w j * (if i = j then (1 : ℝ) else 0)) = 1 := by
    simpa [mul_ite, ← sq, hw] using (EuclideanSpace.real_norm_sq_eq w).symm
  have key : ⟪weighted e w, weighted g w⟫_ℝ - 1 =
      ∑ i, ∑ j, w i * (w j * (⟪e i, g j⟫_ℝ - if i = j then 1 else 0)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [diag]
    rw [weighted, sum_inner]
    simp only [real_inner_smul_left]
    simp only [weighted, inner_sum, real_inner_smul_right]
  rw [key]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hn (i : Fin 3) :
      |∑ j, w i * (w j * (⟪e i, g j⟫_ℝ - if i = j then 1 else 0))| ≤ 3 / 100 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ (1 / 100) (fun j _ => per i j)).trans
    norm_num
  apply (Finset.sum_le_card_nsmul _ _ (3 / 100) (fun i _ => hn i)).trans
  norm_num
-- END READER gram_error

-- BEGIN READER step
theorem step (hw : ‖w‖ = 1) (hee : CloseGram e e) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ g : Fin 3 → E, CloseGram e g →
      ∀ p : Three, (∀ i, p i = -⟪v, g i⟫_ℝ) → 1 / 2 < ⟪w, p⟫_ℝ := by
  have he := abs_le.mp (gram_error hw hee)
  rw [real_inner_self_eq_norm_sq] at he
  have hn : 0 < ‖weighted e w‖ := by
    nlinarith only [he.1, norm_nonneg (weighted e w)]
  have hu : ‖weighted e w‖ < 3 / 2 := by nlinarith only [he.2]
  refine ⟨-(‖weighted e w‖⁻¹ • weighted e w), ?_, ?_⟩
  · rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  intro g hg p hp
  have hid : ⟪w, p⟫_ℝ = ‖weighted e w‖⁻¹ * ⟪weighted e w, weighted g w⟫_ℝ := by
    rw [PiLp.inner_apply, show weighted g w = ∑ i, w i • g i from rfl, inner_sum,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.inner_apply, hp, inner_neg_left, neg_neg, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hid, inv_mul_eq_div, lt_div_iff₀ hn]
  linarith only [(abs_le.mp (gram_error hw hg)).1, hu]
-- END READER step

-- BEGIN READER from_first_variation
theorem from_first_variation {F : X → Three} {s : Set X}
    (arms : ∀ x ∈ s, ∃ e : Fin 3 → E, CloseGram e e ∧
      ∀ v : E, ‖v‖ = 1 → ∃ (γ : ℝ → X) (p : Three) (g : Fin 3 → E),
        γ 0 = x ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), dist (γ t) x ≤ t) ∧
        HasDerivWithinAt (F ∘ γ) p (Ici 0) 0 ∧ CloseGram e g ∧
        ∀ i, p i = -⟪v, g i⟫_ℝ) :
    Directions F s := by
  intro x hx w hw
  obtain ⟨e, he, h⟩ := arms x hx
  obtain ⟨v, hv, hh⟩ := step hw he
  obtain ⟨γ, p, g, h0, hs, hd, hg, hp⟩ := h v hv
  exact ⟨γ, p, h0, hs, hd, hh g hg p hp⟩
-- END READER from_first_variation

end Frame

end RicciFlow.Geometry.DirectionBall

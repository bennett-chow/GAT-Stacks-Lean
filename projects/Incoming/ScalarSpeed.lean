/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar equation.
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.NormNum

/-! # Joint continuity of the speed at positive times

For a concave differentiable time profile the forward secant is a
lower bound for the derivative and the backward secant an upper bound.
Keep the other endpoint of each secant fixed while the point and time
vary. This uses no spatial derivative of the speed.
-/

open Set Filter
open scoped Topology

namespace MMPCheck

variable {X : Type*} [TopologicalSpace X] {T d : ℝ} {f v : ℝ → X → ℝ}

theorem scalar_concave_speed
    (hf : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hc : ∀ x, ConcaveOn ℝ (Ioo 0 T) (fun t => f t x))
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => f r x) (v t x) t) :
    ContinuousOn (fun p : ℝ × X => v p.1 p.2) (Ioo 0 T ×ˢ univ) := by
  intro p hp
  have ho : IsOpen (Ioo 0 T ×ˢ (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hS (t : ℝ) (ht : t ∈ Ioo 0 T) (hne : t ≠ p.1) :
      ContinuousAt (fun q : ℝ × X => slope (fun r => f r q.2) q.1 t) p := by
    have h1 : ContinuousAt (fun q : ℝ × X => f t q.2) p :=
      ContinuousAt.comp (f := fun q : ℝ × X => (t, q.2)) (x := p)
        (hf.continuousAt (ho.mem_nhds ⟨ht, mem_univ _⟩))
        (continuousAt_const.prodMk continuousAt_snd)
    simp only [slope_def_field]
    exact (h1.sub (hf.continuousAt (ho.mem_nhds hp))).div
      (continuousAt_const.sub continuousAt_fst) (sub_ne_zero.mpr hne)
  obtain ⟨hL, hR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp (hd p.1 hp.1 p.2)
  have hfst : Tendsto (fun q : ℝ × X => q.1) (𝓝 p) (𝓝 p.1) := continuousAt_fst
  apply ContinuousAt.continuousWithinAt
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨t, ht, hlt⟩ :=
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hp.1.2)).and
        (hR.eventually (lt_mem_nhds hl))).exists
    have ht' : t ∈ Ioo 0 T := ⟨hp.1.1.trans ht.1, ht.2⟩
    have hlt' : l < slope (fun r => f r p.2) p.1 t := hlt
    filter_upwards [ho.mem_nhds hp, hfst.eventually (gt_mem_nhds ht.1),
      (hS t ht' ht.1.ne').tendsto.eventually (lt_mem_nhds hlt')] with q hq hqt h
    exact lt_of_lt_of_le h
      ((hc q.2).slope_le_of_hasDerivAt hq.1 ht' hqt (hd q.1 hq.1 q.2))
  · obtain ⟨t, ht, htu⟩ :=
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hp.1.1)).and
        (hL.eventually (gt_mem_nhds hu))).exists
    have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hp.1.2⟩
    have htu' : slope (fun r => f r p.2) p.1 t < u := htu
    filter_upwards [ho.mem_nhds hp, hfst.eventually (lt_mem_nhds ht.2),
      (hS t ht' ht.2.ne).tendsto.eventually (gt_mem_nhds htu')] with q hq htq h
    have hs := (hc q.2).le_slope_of_hasDerivAt ht' hq.1 htq (hd q.1 hq.1 q.2)
    rw [slope_comm] at hs
    exact lt_of_le_of_lt hs h

/-- Recover the uncorrected speed by adding d(log t + 1). The
incoming affine comparison theorem supplies the corrected concavity. -/
theorem scalar_speed_continuous
    (hf : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hc : ∀ x, ConcaveOn ℝ (Ioo 0 T) (fun t => f t x - d * t * Real.log t))
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => f r x) (v t x) t) :
    ContinuousOn (fun p : ℝ × X => v p.1 p.2) (Ioo 0 T ×ˢ univ) := by
  let g := fun t x => f t x - d * t * Real.log t
  let w := fun t x => v t x - d * (Real.log t + 1)
  have hg : ContinuousOn (fun p : ℝ × X => g p.1 p.2) (Ioo 0 T ×ˢ univ) := by
    simp only [g, mul_assoc]
    exact hf.sub (continuous_const.mul (Real.continuous_mul_log.comp continuous_fst)).continuousOn
  have hw (t : ℝ) (ht : t ∈ Ioo 0 T) (x : X) :
      HasDerivAt (fun r => g r x) (w t x) t := by
    simp only [g, w, mul_assoc]
    exact (hd t ht x).sub ((Real.hasDerivAt_mul_log ht.1.ne').const_mul d)
  have hl : ContinuousOn (fun p : ℝ × X => Real.log p.1) (Ioo 0 T ×ˢ univ) :=
    continuous_fst.continuousOn.log (fun _ hp => hp.1.1.ne')
  have h := scalar_concave_speed hg hc hw
  have h' : ContinuousOn (fun p : ℝ × X => w p.1 p.2 + d * (Real.log p.1 + 1))
      (Ioo 0 T ×ˢ univ) :=
    h.add (continuousOn_const.mul (hl.add (continuousOn_const (c := (1 : ℝ)))))
  simpa only [w, sub_add_cancel] using h'

/-- At a single proper time let D be the positive metric volume
density. Recover continuity of the fixed multiplier from the speed. -/
theorem scalar_multiplier_continuous {D R V : X → ℝ} (hD : Continuous D)
    (hd : ∀ x, 0 < D x) (hr : ∀ x, 0 < R x) (hv : Continuous V)
    (he : ∀ x, V x = 2 * Real.log (D x / R x)) : Continuous R := by
  have h : R = fun x => D x / Real.exp (V x / 2) := by
    funext x
    rw [he, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.exp_log (div_pos (hd x) (hr x)), div_div_eq_mul_div, mul_comm,
      mul_div_cancel_right₀ _ (hd x).ne']
  rw [h]
  exact hD.div (Real.continuous_exp.comp (hv.div_const 2)) (fun x => (Real.exp_pos _).ne')

end MMPCheck

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Differentiating the weighted sublevel deficit

At heights with no point mass, the derivative of the integral of
`(s-f)+ w` is the actual weighted strict-sublevel integral. The weight may
be signed. Integrability at one height and of the weight suffices.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

/-- The positive-part deficit is exactly the strict-sublevel integral;
this identity does not require integrability. -/
theorem integral_sublevel_deficit_eq_setIntegral
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) (w : α → ℝ) (s : ℝ) :
    (∫ x, max (s - f x) 0 * w x ∂μ) = ∫ x in {x | f x < s}, (s - f x) * w x ∂μ := by
  rw [← integral_indicator (measurableSet_lt hf measurable_const)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f x < s
  · rw [Set.indicator_of_mem (show x ∈ {y | f y < s} from hx),
      max_eq_left (sub_pos.mpr hx).le]
  · rw [Set.indicator_of_notMem (show x ∉ {y | f y < s} from hx),
      max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)), zero_mul]

/-- Differentiation of an actual sublevel deficit without a regular-value
assumption. The level-null hypothesis prevents the kink from carrying mass. -/
theorem hasDerivAt_integral_sublevel_deficit
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f w : α → ℝ}
    (hf : Measurable f) (hw : Integrable w μ) {s : ℝ}
    (hint : Integrable (fun x => max (s - f x) 0 * w x) μ)
    (hlevel : μ {x | f x = s} = 0) :
    HasDerivAt (fun t => ∫ x, max (t - f x) 0 * w x ∂μ)
      (∫ x in {x | f x < s}, w x ∂μ) s := by
  let F : ℝ → α → ℝ := fun t x => max (t - f x) 0 * w x
  let q : α → ℝ := {x | f x < s}.indicator w
  have hU : MeasurableSet {x | f x < s} := measurableSet_lt hf measurable_const
  have hm (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    ((hf.const_sub t).max measurable_const).aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hq : AEStronglyMeasurable q μ := hw.aestronglyMeasurable.indicator hU
  have hlip (x : α) : LipschitzWith (Real.nnabs (w x)) (fun t => F t x) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    have hmax := (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul (t - f x) (u - f x)
    simp only [id_eq, NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right] at hmax
    dsimp [F]
    rw [Real.dist_eq, ← sub_mul, abs_mul, Real.dist_eq]
    change _ ≤ |w x| * |t - u|
    nlinarith [abs_nonneg (w x)]
  have hdiff : ∀ᵐ x ∂μ, HasDerivAt (fun t => F t x) (q x) s := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hlevel] with x hx
    by_cases hxs : f x < s
    · have hd := ((hasDerivAt_id s).sub_const (f x)).mul_const (w x)
      rw [show q x = w x from Set.indicator_of_mem (show x ∈ {y | f y < s} from hxs) w]
      apply (hd.congr_deriv (one_mul _)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hxs] with t ht
      dsimp [F]
      rw [max_eq_left (sub_pos.mpr ht).le]
    · have hsx : s < f x := lt_of_le_of_ne (le_of_not_gt hxs) (Ne.symm hx)
      rw [show q x = 0 from Set.indicator_of_notMem (show x ∉ {y | f y < s} from hxs) w]
      apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hsx] with t ht
      dsimp [F]
      rw [max_eq_right (sub_neg.mpr ht).le, zero_mul]
  have h := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (F' := q) (bound := w) (s := univ) (x₀ := s) univ_mem
    (Filter.Eventually.of_forall hm) hint hq
    (Filter.Eventually.of_forall (fun x => (hlip x).lipschitzOnWith)) hw hdiff
  simpa only [F, q, integral_indicator hU] using h.2

/-- The same derivative needs integrability only below one larger height.
This applies to infinite-volume manifolds with compact potential sublevels. -/
theorem hasDerivAt_integral_sublevel_deficit_of_local_integrability
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f w : α → ℝ}
    (hf : Measurable f) {s b : ℝ} (hs : s < b)
    (hw : IntegrableOn w {x | f x ≤ b} μ)
    (hint : IntegrableOn (fun x => max (s - f x) 0 * w x) {x | f x ≤ b} μ)
    (hlevel : μ {x | f x = s} = 0) :
    HasDerivAt (fun t => ∫ x, max (t - f x) 0 * w x ∂μ)
      (∫ x in {x | f x < s}, w x ∂μ) s := by
  have hzero : (μ.restrict {x | f x ≤ b}) {x | f x = s} = 0 := by
    rw [Measure.restrict_apply (measurableSet_eq_fun hf measurable_const)]
    exact measure_mono_null inter_subset_left hlevel
  have h := hasDerivAt_integral_sublevel_deficit hf hw hint hzero
  rw [Measure.restrict_restrict_of_subset
    (show {x | f x < s} ⊆ {x | f x ≤ b} from fun _ hx => hx.le.trans hs.le)] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hs] with t ht
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [max_eq_right (show t - f x ≤ 0 by
    have hbx : b < f x := lt_of_not_ge hx
    exact sub_nonpos.mpr ((show t < b from ht).trans hbx).le), zero_mul]

end MeasureTheory

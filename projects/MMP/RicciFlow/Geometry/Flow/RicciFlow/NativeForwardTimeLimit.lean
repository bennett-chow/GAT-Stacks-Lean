/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSliceComparison

/-! # Temporal remainder for the forward difference estimate -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

/-- An averaged forward difference remembers both endpoint traces.
One full-measure set of clocks works for all pairs. -/
def nativeForwardTimeRemainder (T : ℝ) (G : ℝ → ℝ) : Prop :=
  let P := fun t => ∫ s in (0 : ℝ)..t, G s
  let R := fun h t => (h * G t - (P (t + h) - P t)) / h ^ 2
  ∃ A ⊆ Ioo (0 : ℝ) T, (∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ A) ∧
    ∀ a ∈ A, ∀ b ∈ A, a < b →
      (∀ h ∈ Ioo 0 (T - b), IntegrableOn (R h) (Icc a b)) ∧
      Tendsto (fun h => ∫ t in a..b, R h t) (𝓝[>] 0) (𝓝 ((G a - G b) / 2))

/-- Pointwise remainders for differentiable functions and the endpoint
formula for an arbitrary integrable function of the forward clock. -/
def nativeForwardTimeLimitContract : Prop :=
  (∀ (f : ℝ → ℝ) (a d : ℝ), HasDerivAt f d a →
    (∃ r > a, ContinuousOn f (Icc a r)) →
    Tendsto (fun h => ((∫ s in a..a + h, f s) - h * f a) / h ^ 2)
      (𝓝[>] 0) (𝓝 (d / 2))) ∧
  ∀ (T : ℝ) (G : ℝ → ℝ), 0 < T → IntegrableOn G (Icc 0 T) →
    nativeForwardTimeRemainder T G

private lemma linear_integral (a d h : ℝ) :
    (∫ r in a..a + h, (r - a) * d) = h ^ 2 * d / 2 := by
  have hi : IntervalIntegrable (fun r => (r - a) * d) volume a (a + h) :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => (r - a) ^ 2 * d / 2) _ hi]
  · ring
  · intro r _
    convert ((((hasDerivAt_id' r).sub_const a).pow 2).mul_const d).div_const 2 using 1
    ring

private lemma primitive_remainder (f : ℝ → ℝ) (a d : ℝ) (hd : HasDerivAt f d a)
    (hc : ∃ r > a, ContinuousOn f (Icc a r)) :
    Tendsto (fun h => ((∫ s in a..a + h, f s) - h * f a) / h ^ 2)
      (𝓝[>] 0) (𝓝 (d / 2)) := by
  obtain ⟨r, hr, hc⟩ := hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' := half_pos hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.def hε')
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (sub_pos.mpr hr))] with h hh
  have hh' := hh.1
  have hab : a ≤ a + h := le_add_of_nonneg_right hh'.le
  have hi : IntervalIntegrable f volume a (a + h) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hc.mono (Icc_subset_Icc le_rfl (by linarith [(lt_min_iff.mp hh.2).2]))
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + h)
    (f := fun x => f x - f a - (x - a) * d) (C := ε / 2 * h) (by
      intro x hx
      rw [uIoc_of_le hab] at hx
      have hdist : dist x a ≤ h := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
        linarith [hx.2]
      have h' := hbound (hdist.trans_lt (lt_min_iff.mp hh.2).1)
      rw [dist_eq_norm] at hdist
      exact h'.trans (mul_le_mul_of_nonneg_left hdist hε'.le))
  have hi' : IntervalIntegrable (fun x => (x - a) * d) volume a (a + h) :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi.sub intervalIntegrable_const) hi',
    intervalIntegral.integral_sub hi intervalIntegrable_const, linear_integral,
    intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, abs_of_pos hh',
    Real.norm_eq_abs] at hb
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [show ((∫ s in a..a + h, f s) - h * f a) / h ^ 2 - d / 2 =
    ((∫ s in a..a + h, f s) - h * f a - h ^ 2 * d / 2) / h ^ 2 by field_simp,
    abs_div, abs_of_nonneg (sq_nonneg h), div_le_iff₀ (by positivity : 0 < h ^ 2)]
  exact hb.trans_eq (by ring)

private lemma shift_identity {a b T h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (hh : h ∈ Ioo 0 (T - b)) (G : ℝ → ℝ) (hi : IntegrableOn G (Icc 0 T)) :
    let P := fun t => ∫ s in (0 : ℝ)..t, G s
    let R := fun t => (h * G t - (P (t + h) - P t)) / h ^ 2
    IntegrableOn R (Icc a b) ∧
      (∫ t in a..b, R t) = ((∫ t in a..a + h, P t) - h * P a) / h ^ 2 -
        ((∫ t in b..b + h, P t) - h * P b) / h ^ 2 := by
  intro P R
  have hT := (ha.trans hab).trans hb.le
  have hi₀ : IntervalIntegrable G volume 0 T := by
    rwa [intervalIntegrable_iff', uIcc_of_le hT]
  have hc : ContinuousOn P (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using
      (hi₀.absolutelyContinuousOnInterval_intervalIntegral
        (by simp : (0 : ℝ) ∈ uIcc 0 T)).continuousOn
  have hsub := Icc_subset_Icc ha hb.le
  have hmap : MapsTo (fun t => t + h) (Icc a b) (Icc 0 T) := by
    intro t ht
    exact ⟨add_nonneg (ha.trans ht.1) hh.1.le, by linarith [ht.2, hh.2]⟩
  have hs : ContinuousOn (fun t => P (t + h)) (Icc a b) :=
    hc.comp (continuousOn_id.add continuousOn_const) hmap
  have hu (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) T) (hy : y ∈ Icc (0 : ℝ) T) :
      IntervalIntegrable P volume x y := (hc.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hx : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hy : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hj := hu a b (hsub hx) (hsub hy)
  have hk := hu (a + h) (b + h) (hmap hx) (hmap hy)
  have hm := hu a (a + h) (hsub hx) (hmap hx)
  have ho : IntervalIntegrable (fun t => P (t + h)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have he : (∫ t in a..b, G t) = P b - P a := by
    have hx' : IntervalIntegrable G volume 0 a :=
      (intervalIntegrable_iff').mpr (hi.mono_set (uIcc_subset_Icc ⟨le_rfl, hT⟩ (hsub hx)))
    have hy' : IntervalIntegrable G volume 0 b :=
      (intervalIntegrable_iff').mpr (hi.mono_set (uIcc_subset_Icc ⟨le_rfl, hT⟩ (hsub hy)))
    exact (intervalIntegral.integral_interval_sub_left hy' hx').symm
  have hgi : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff').mpr (hi.mono_set (uIcc_subset_Icc (hsub hx) (hsub hy)))
  constructor
  · exact ((hi.mono_set hsub).const_mul h |>.sub
      ((hs.sub (hc.mono hsub)).integrableOn_Icc)).div_const _
  dsimp only [R]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hgi.const_mul h) (ho.sub hj),
    intervalIntegral.integral_const_mul, he, intervalIntegral.integral_sub ho hj,
    intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm hk hj hm.symm,
    intervalIntegral.integral_symm (a := a + h) (b := a),
    intervalIntegral.integral_symm (a := b + h) (b := b)]
  ring

/-- The time correction uses only integrability of the original energy. -/
theorem native_forward_time_limit : nativeForwardTimeLimitContract := by
  refine ⟨primitive_remainder, ?_⟩
  intro T G hT hi
  unfold nativeForwardTimeRemainder
  intro P R
  have hint : IntervalIntegrable G volume 0 T := by
    rwa [intervalIntegrable_iff', uIcc_of_le hT.le]
  have h0 : (0 : ℝ) ∈ uIcc 0 T := by simp
  have hc : ContinuousOn P (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using
      (hint.absolutelyContinuousOnInterval_intervalIntegral h0).continuousOn
  let A := {t ∈ Ioo 0 T | HasDerivAt P (G t) t}
  refine ⟨A, fun _ h => h.1, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht htK
    exact ⟨htK, ht (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self htK) 0 h0⟩
  intro a ha b hb hab
  refine ⟨fun h hh => (shift_identity ha.1.1.le hab.le hb.1.2 hh G hi).1, ?_⟩
  have hl := primitive_remainder P a (G a) ha.2
    ⟨T, ha.1.2, hc.mono (Icc_subset_Icc ha.1.1.le le_rfl)⟩
  have hr := primitive_remainder P b (G b) hb.2
    ⟨T, hb.1.2, hc.mono (Icc_subset_Icc hb.1.1.le le_rfl)⟩
  rw [sub_div]
  refine (hl.sub hr).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb.1.2)] with h hh
  exact (shift_identity ha.1.1.le hab.le hb.1.2 hh G hi).2.symm

end DifferentialGeometry.PDE.RicciFlow
end

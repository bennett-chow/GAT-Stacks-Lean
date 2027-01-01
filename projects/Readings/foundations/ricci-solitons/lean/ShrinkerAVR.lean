/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ordinary volume at infinity on a shrinker

The geometric part of the book supplies a differentiable combination H even
at critical values. Only its value and first derivative are used here.
The final comparison uses the distance estimates at both ends.
-/

namespace RicciFlow.Geometry.ShrinkerAVR

open Filter MeasureTheory Set
open scoped Topology

/-- Differentiate the corrected volume without differentiating either sublevel integral.
Here m is half the dimension, V the volume and a the average scalar curvature at c. -/
-- BEGIN READER corrected_derivative
theorem corrected_derivative {H : ℝ → ℝ} {c m a V : ℝ} (hc : 0 < c) (ha : a < c)
    (hval : H c = (c - a) * V) (hder : HasDerivAt H ((m + 1 - a) * V) c) :
    HasDerivAt (fun x : ℝ => x ^ (-(m + 1)) * H x)
      (-((c - (m + 1)) / (c - a) * (a / c)) * (c ^ (-(m + 1)) * H c)) c := by
  convert (Real.hasDerivAt_rpow_const (p := -(m + 1)) (Or.inl hc.ne')).mul hder using 1
  rw [Real.rpow_sub_one hc.ne', hval]
  have hca := sub_pos.mpr ha
  field_simp
  ring
-- END READER corrected_derivative

/-- On the indicated tail the logarithmic decay is comparable with a/c. -/
-- BEGIN READER decay_bounds
theorem decay_bounds {m c a : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hc : 2 * (m + 1) ≤ c) :
    a / c / 2 ≤ (c - (m + 1)) / (c - a) * (a / c) ∧
    (c - (m + 1)) / (c - a) * (a / c) ≤ a / c := by
  have hp : 0 < c - a := by linarith
  have hn : 0 ≤ a / c := div_nonneg ha (by linarith)
  have hl : 1 / 2 ≤ (c - (m + 1)) / (c - a) := (le_div_iff₀ hp).mpr (by linarith)
  have hu : (c - (m + 1)) / (c - a) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl hn]
  · exact (mul_le_mul_of_nonneg_right hu hn).trans (one_mul _).le
-- END READER decay_bounds

/-- Positive volume with nonnegative logarithmic decay has a finite limit. -/
-- BEGIN READER decay_limit
theorem decay_limit {P D : ℝ → ℝ} {T : ℝ} (hp : ∀ x ≥ T, 0 < P x)
    (hd : ∀ x ≥ T, 0 ≤ D x) (h : ∀ x ≥ T, HasDerivAt P (-D x * P x) x) :
    AntitoneOn P (Ici T) ∧ ∃ L : ℝ, 0 ≤ L ∧ Tendsto P atTop (𝓝 L) := by
  have hmono : AntitoneOn P (Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have ht : T ≤ x := interior_subset hx
    rw [(h x ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hd x ht)) (hp x ht).le
  let Q := fun x => P (max T x)
  have hq : Antitone Q := fun _ _ hxy =>
    hmono (mem_Ici.mpr (le_max_left T _)) (mem_Ici.mpr (le_max_left T _)) (max_le_max le_rfl hxy)
  have hb : BddBelow (range Q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (hp _ (le_max_left _ _)).le
  have he : Q =ᶠ[atTop] P := by
    filter_upwards [eventually_ge_atTop T] with x hx
    exact congrArg P (max_eq_right hx)
  have hl := (tendsto_atTop_ciInf hq hb).congr' he
  exact ⟨hmono, _, ge_of_tendsto hl ((eventually_ge_atTop T).mono fun x hx => (hp x hx).le), hl⟩
-- END READER decay_limit

/-- A positive limit is equivalent to integrability of a comparable nonnegative rate.
In the book N is the sublevel average divided by the potential threshold. -/
-- BEGIN READER positive_iff
theorem positive_iff {P D N : ℝ → ℝ} {T L : ℝ} (hp : ∀ x ≥ T, 0 < P x)
    (hder : ∀ x ≥ T, HasDerivAt P (-D x * P x) x) (hl : Tendsto P atTop (𝓝 L))
    (hm : ContinuousOn N (Ioi T)) (hd : ContinuousOn D (Ioi T))
    (hn : ∀ x > T, 0 ≤ N x)
    (hb : ∀ x > T, N x / 2 ≤ D x ∧ D x ≤ N x) :
    0 < L ↔ IntegrableOn N (Ioi T) := by
  let G := fun x => -Real.log (P x)
  have hg : ∀ x ∈ Ici T, HasDerivAt G (D x) x := by
    intro x hx
    have hpx := hp x hx
    convert ((hder x hx).log hpx.ne').neg using 1
    field_simp
  have hdn (x : ℝ) (hx : x ∈ Ioi T) : 0 ≤ D x :=
    (div_nonneg (hn x hx) (by norm_num : (0 : ℝ) ≤ 2)).trans (hb x hx).1
  constructor
  · intro hL
    have hi := integrableOn_Ioi_deriv_of_nonneg' hg hdn (hl.log hL.ne').neg
    apply (hi.const_mul 2).mono' (hm.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x hx)]
    linarith [(hb x hx).1]
  · intro hi
    have hdi : IntegrableOn D (Ioi T) := by
      apply hi.mono' (hd.aestronglyMeasurable measurableSet_Ioi)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hdn x hx)]
      exact (hb x hx).2
    have ht := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
      (fun x hx => hg x (mem_Ici.mpr (mem_Ioi.mp hx).le)) hdi
    have he : (fun x => Real.exp (-G x)) =ᶠ[atTop] P := by
      filter_upwards [eventually_ge_atTop T] with x hx
      simp only [G, neg_neg, Real.exp_log (hp x hx)]
    rw [tendsto_nhds_unique hl (((Real.continuous_exp.tendsto _).comp ht.neg).congr' he)]
    exact Real.exp_pos _
-- END READER positive_iff

/-- The correction has relative size at most m/c, so it leaves the limit unchanged. -/
-- BEGIN READER uncorrected_limit
theorem uncorrected_limit {P U a : ℝ → ℝ} {L m : ℝ} (hl : Tendsto P atTop (𝓝 L))
    (ha : ∀ᶠ c in atTop, 0 ≤ a c ∧ a c ≤ m)
    (h : ∀ᶠ c in atTop, P c = (1 - a c / c) * U c) :
    Tendsto U atTop (𝓝 L) := by
  have hz : Tendsto (fun c => a c / c) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := m)).div_atTop tendsto_id) ?_ ?_
    · filter_upwards [ha, eventually_gt_atTop 0] with c hc hp
      exact div_nonneg hc.1 hp.le
    · filter_upwards [ha, eventually_gt_atTop 0] with c hc hp
      exact div_le_div_of_nonneg_right hc.2 hp.le
  have hf : Tendsto (fun c => 1 - a c / c) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  have hq := hl.div hf one_ne_zero
  rw [div_one] at hq
  apply hq.congr'
  filter_upwards [h, hf.eventually_ne one_ne_zero] with c he hne
  rw [Pi.div_apply, he]
  exact mul_div_cancel_left₀ _ hne
-- END READER uncorrected_limit

/-- Transfer a normalized limit from sublevels to metric balls by two shifted radii. -/
-- BEGIN READER ball_limit
theorem ball_limit {U B : ℝ → ℝ} {K L : ℝ} {n : ℕ} (hu : Tendsto U atTop (𝓝 L))
    (h : ∀ᶠ r in atTop, U (r - K) * (1 - K / r) ^ n ≤ B r ∧
      B r ≤ U (r + K) * (1 + K / r) ^ n) :
    Tendsto B atTop (𝓝 L) := by
  have hz : Tendsto (fun r : ℝ => K / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₁ := (hu.comp (tendsto_atTop_add_const_right atTop (-K) tendsto_id)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow n)
  have h₂ := (hu.comp (tendsto_atTop_add_const_right atTop K tendsto_id)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).add hz).pow n)
  simp only [Function.comp_def, ← sub_eq_add_neg, sub_zero, add_zero, one_pow, mul_one] at h₁ h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (h.mono fun _ hx => hx.1) (h.mono fun _ hx => hx.2)
-- END READER ball_limit

end RicciFlow.Geometry.ShrinkerAVR

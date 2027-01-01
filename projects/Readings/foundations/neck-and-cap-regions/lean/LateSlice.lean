/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One incoming interval for the whole disappearing region

An upper derivative bound where the scalar exceeds a threshold gives
a one-sided bound for its clipped reciprocal. Only pointwise terminal
limits are needed to get a common time interval for all discarded points.
We also give the argument using compact capture of the low sublevels.
These are scalar and compactness implications, with geometric inputs
specified in the statements.
-/

open Set Filter Topology

noncomputable section
namespace RicciFlow.Poincare.LateSlice

def gauge (k y : ℝ) := (max k y)⁻¹

def Growth (R : ℝ → ℝ) (k C a T : ℝ) : Prop :=
  ContinuousOn R (Ioo a T) ∧
    ∀ s ∈ Ioo a T, k < R s → ∃ v, HasDerivAt R v s ∧ v ≤ C * R s ^ 2

-- BEGIN READER last_level
theorem last_level {R : ℝ → ℝ} {t u L : ℝ} (htu : t ≤ u)
    (hc : ContinuousOn R (Icc t u)) (ht : R t ≤ L) (hu : L < R u) :
    ∃ c ∈ Ico t u, R c = L ∧ ∀ s ∈ Ioc c u, L < R s := by
  let S := Icc t u ∩ R ⁻¹' {L}
  have hS : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨y, hy, hRy⟩ := intermediate_value_Icc htu hc (show L ∈ Icc (R t) (R u) from
    ⟨ht, hu.le⟩)
  obtain ⟨c, hmem, hmax⟩ := (isCompact_Icc.of_isClosed_subset hS
    (show S ⊆ Icc t u from inter_subset_left)).exists_isGreatest ⟨y, hy, hRy⟩
  have he : R c = L := hmem.2
  have hcu : c < u := hmem.1.2.lt_of_ne (by rintro rfl; exact hu.ne he.symm)
  refine ⟨c, ⟨hmem.1.1, hcu⟩, he, ?_⟩
  intro s hs
  by_contra! h
  have sub := Icc_subset_Icc (hmem.1.1.trans hs.1.le) (le_refl u)
  obtain ⟨z, hz, hRz⟩ := intermediate_value_Icc hs.2 (hc.mono sub)
    (show L ∈ Icc (R s) (R u) from ⟨h, hu.le⟩)
  exact (hs.1.trans_le hz.1).not_ge (hmax ⟨sub hz, hRz⟩)
-- END READER last_level

-- BEGIN READER high_interval
theorem high_interval {R : ℝ → ℝ} {a T k C c u : ℝ} (hg : Growth R k C a T)
    (hk : 0 < k) (ha : a < c) (hu : u < T) (hcu : c < u) (hc : k ≤ R c)
    (hhigh : ∀ s ∈ Ioc c u, k < R s) :
    (R c)⁻¹ ≤ (R u)⁻¹ + C * (u - c) := by
  have sub := Icc_subset_Ioo ha hu
  have hpos : ∀ s ∈ Icc c u, R s ≠ 0 := by
    intro s hs
    rcases hs.1.eq_or_lt with h|h
    · exact h ▸ (hk.trans_le hc).ne'
    · exact (hk.trans (hhigh s ⟨h, hs.2⟩)).ne'
  have hd (s) (hs : s ∈ Ioo c u) :
      DifferentiableAt ℝ R⁻¹ s ∧ -C ≤ deriv R⁻¹ s := by
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨v, hv, hvC⟩ := hg.2 s (sub hs') (hhigh s ⟨hs.1, hs.2.le⟩)
    have hi := hv.inv (hpos s hs')
    refine ⟨hi.differentiableAt, ?_⟩
    rw [hi.deriv, le_div_iff₀ (sq_pos_of_ne_zero (hpos s hs')), neg_mul, neg_le_neg_iff]
    exact hvC
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope R⁻¹ hcu ((hg.1.mono sub).inv₀ hpos)
    (fun x hx => (hd x hx).1.differentiableWithinAt)
  have hb := (hd s hs).2
  rw [he, le_div_iff₀ (sub_pos.mpr hcu), Pi.inv_apply, Pi.inv_apply] at hb
  linarith
-- END READER high_interval

-- BEGIN READER forward
theorem forward {R : ℝ → ℝ} {a T k C t u : ℝ} (hg : Growth R k C a T)
    (hk : 0 < k) (hC : 0 ≤ C) (hat : a < t) (hu : u < T) (htu : t ≤ u) :
    gauge k (R t) ≤ gauge k (R u) + C * (u - t) := by
  have hL : k ≤ max k (R t) := le_max_left _ _
  by_cases h : max k (R t) < R u
  · obtain ⟨c, hc, he, htail⟩ := last_level htu (hg.1.mono (Icc_subset_Ioo hat hu))
      (le_max_right _ _) h
    have hm := high_interval hg hk (hat.trans_le hc.1) hu hc.2 (hL.trans_eq he.symm)
      (fun s hs => hL.trans_lt (htail s hs))
    unfold gauge
    rw [max_eq_right (hL.trans_lt h).le, ← he]
    exact hm.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hc.1 u) hC) _)
  · have hh : max k (R u) ≤ max k (R t) := max_le hL (le_of_not_gt h)
    exact le_add_of_le_of_nonneg ((inv_le_inv₀ (hk.trans_le hL)
      (hk.trans_le (le_max_left _ _))).mpr hh) (mul_nonneg hC (sub_nonneg.mpr htu))
-- END READER forward

/-- A singular point, or a regular point with terminal scalar at least L. -/
def Terminal (R : ℝ → ℝ) (T L : ℝ) : Prop :=
  Tendsto R (𝓝[<] T) atTop ∨ ∃ y, L ≤ y ∧ Tendsto R (𝓝[<] T) (𝓝 y)

-- BEGIN READER terminal_gauge
theorem terminal_gauge {R : ℝ → ℝ} {T L k : ℝ} (hk : 0 < k) (hL : k < L)
    (h : Terminal R T L) :
    ∃ b ≤ L⁻¹, Tendsto (fun u => gauge k (R u)) (𝓝[<] T) (𝓝 b) := by
  rcases h with h|⟨y, hy, ht⟩
  · refine ⟨0, (inv_pos.mpr (hk.trans hL)).le, ?_⟩
    apply (tendsto_inv_atTop_zero.comp h).congr'
    filter_upwards [h.eventually_ge_atTop k] with t ht
    exact congrArg Inv.inv (max_eq_right ht).symm
  · have hp := hk.trans_le (hL.le.trans hy)
    refine ⟨y⁻¹, (inv_le_inv₀ hp (hk.trans hL)).mpr hy, ?_⟩
    have ht' := (tendsto_const_nhds (x := k)).max ht
    rw [max_eq_right (hL.le.trans hy)] at ht'
    exact ht'.inv₀ hp.ne'
-- END READER terminal_gauge

-- BEGIN READER from_end
theorem from_end {R : ℝ → ℝ} {a T k C t L : ℝ} (hg : Growth R k C a T)
    (hk : 0 < k) (hC : 0 ≤ C) (hL : k < L) (he : Terminal R T L)
    (ht : t ∈ Ioo a T) :
    gauge k (R t) ≤ L⁻¹ + C * (T - t) := by
  obtain ⟨b, hb, hlim⟩ := terminal_gauge hk hL he
  have hu : Tendsto (fun u : ℝ => u) (𝓝[<] T) (𝓝 T) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  suffices gauge k (R t) ≤ b + C * (T - t) by linarith
  apply ge_of_tendsto (hlim.add ((hu.sub_const t).const_mul C))
  filter_upwards [Ioo_mem_nhdsLT ht.2] with u hut
  exact forward hg hk hC ht.1 hut.2 hut.1.le
-- END READER from_end

-- BEGIN READER above
theorem above {R : ℝ → ℝ} {a T k C t L : ℝ} (hg : Growth R k C a T)
    (hk : 0 < k) (hC : 0 ≤ C) (hL : k < L) (he : Terminal R T L)
    (ht : t ∈ Ioo a T) (hgap : C * (T - t) < k⁻¹ - L⁻¹) :
    k < R t := by
  have h := from_end hg hk hC hL he ht
  by_contra! hlow
  rw [gauge, max_eq_left hlow] at h
  linarith
-- END READER above

-- BEGIN READER scale_gap
theorem scale_gap {R : ℝ → ℝ} {a T C t r ρ : ℝ}
    (hρ : 0 < ρ) (hr : ρ < r) (hC : 0 ≤ C)
    (hg : Growth R (r ^ 2)⁻¹ C a T) (he : Terminal R T (ρ ^ 2)⁻¹)
    (ht : t ∈ Ioo a T) (h : C * (T - t) < r ^ 2 - ρ ^ 2) :
    (r ^ 2)⁻¹ < R t := by
  have hsq : ρ ^ 2 < r ^ 2 := by nlinarith
  have hpos := sq_pos_of_pos hρ
  exact above hg (inv_pos.mpr (hpos.trans hsq)) hC
    ((inv_lt_inv₀ (hpos.trans hsq) hpos).mpr hsq) he ht (by simpa using h)
-- END READER scale_gap

variable {X : Type*} {R : X → ℝ → ℝ} {a T k C L : ℝ}

-- BEGIN READER room
theorem room (ha : a < T) (hk : 0 < k) (hL : k < L) (C : ℝ) :
    ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T ∧ C * (T - t) < k⁻¹ - L⁻¹ := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[<] T) (𝓝 T) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp : 0 < k⁻¹ - L⁻¹ := sub_pos.mpr ((inv_lt_inv₀ (hk.trans hL) hk).mpr hL)
  have ht : Tendsto (fun t => C * (T - t)) (𝓝[<] T) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := T)).sub hu).const_mul C
  exact (eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).and (ht.eventually (gt_mem_nhds hp))
-- END READER room

-- BEGIN READER common_time
theorem common_time {F : Set X} (ha : a < T) (hk : 0 < k) (hC : 0 ≤ C) (hL : k < L)
    (hg : ∀ x ∈ F, Growth (R x) k C a T) (he : ∀ x ∈ F, Terminal (R x) T L) :
    ∃ d ∈ Ico a T, ∀ t ∈ Ioo d T, ∀ x ∈ F, k < R x t := by
  obtain ⟨d, hd, hgap⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha).mp
    (room ha hk hL C)
  refine ⟨d, hd, ?_⟩
  intro t h x hx
  exact above (hg x hx) hk hC hL (he x hx) (hgap h).1 (hgap h).2
-- END READER common_time

/-- Lower derivative bound written as an upper bound for the opposite derivative. -/
def Fall (U : ℝ → ℝ) (q B b S : ℝ) : Prop :=
  ContinuousOn U (Ioo b S) ∧
    ∀ s ∈ Ioo b S, q < U s → ∃ v, HasDerivAt U v s ∧ -v ≤ B * U s ^ 2

-- BEGIN READER reverse_time
theorem reverse_time {U : ℝ → ℝ} (h : Fall U k C a T) :
    Growth (fun s => U (-s)) k C (-T) (-a) := by
  have hf : MapsTo (fun s => -s) (Ioo (-T) (-a)) (Ioo a T) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨h.1.comp continuousOn_id.neg hf, ?_⟩
  intro s hs hk
  obtain ⟨v, hv, hb⟩ := h.2 (-s) (hf hs) hk
  refine ⟨-v, ?_, hb⟩
  simpa [Function.comp_def] using hv.comp s (hasDerivAt_id' s).neg
-- END READER reverse_time

-- BEGIN READER backward
theorem backward {U : ℝ → ℝ} {s t : ℝ} (h : Fall U k C a T)
    (hk : 0 < k) (hC : 0 ≤ C) (hs : a < s) (ht : t < T) (hst : s ≤ t) :
    gauge k (U t) ≤ gauge k (U s) + C * (t - s) := by
  have hb := forward (reverse_time h) hk hC (neg_lt_neg ht) (neg_lt_neg hs) (neg_le_neg hst)
  simpa only [neg_neg, neg_sub_neg] using hb
-- END READER backward

/-- The single scalar sublevel at the fixed, earlier time s, in reciprocal units. -/
def low (R : X → ℝ → ℝ) (k L s : ℝ) :=
  {x : X | (k⁻¹ + L⁻¹) / 2 ≤ gauge k (R x s)}

-- BEGIN READER outside
theorem outside {x : X} {s : ℝ} (hg : Growth (R x) k C a T)
    (hk : 0 < k) (hC : 0 ≤ C) (hL : k < L) (he : Terminal (R x) T L)
    (hs : s ∈ Ioo a T) (hgap : 2 * C * (T - s) < k⁻¹ - L⁻¹) :
    x ∉ low R k L s := by
  intro hx
  have hu := from_end hg hk hC hL he hs
  change (k⁻¹ + L⁻¹) / 2 ≤ gauge k (R x s) at hx
  linarith
-- END READER outside

-- BEGIN READER inside
theorem inside {x : X} {s t : ℝ} (hf : Fall (R x) k C a T)
    (hk : 0 < k) (hC : 0 ≤ C) (hs : a < s) (ht : t ∈ Ico s T)
    (hgap : 2 * C * (T - s) < k⁻¹ - L⁻¹) (hx : R x t ≤ k) :
    x ∈ low R k L s := by
  have hb := backward hf hk hC hs ht.2 ht.1
  have hl : gauge k (R x t) = k⁻¹ := by rw [gauge, max_eq_left hx]
  change (k⁻¹ + L⁻¹) / 2 ≤ gauge k (R x s)
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left ht.2.le s) hC]
-- END READER inside

variable [TopologicalSpace X] [CompactSpace X]

-- BEGIN READER capture
theorem capture {Ω : Set X} (ha : a < T) (hk : 0 < k) (hC : 0 ≤ C) (hL : k < L)
    (hg : ∀ x, Growth (R x) k C a T) (hf : ∀ x, Fall (R x) k C a T)
    (hc : ∀ t ∈ Ioo a T, Continuous (fun x => R x t))
    (hsing : ∀ x ∉ Ω, Tendsto (R x) (𝓝[<] T) atTop) :
    ∃ s ∈ Ioo a T, IsCompact (low R k L s) ∧ low R k L s ⊆ Ω ∧
      ∀ t ∈ Ico s T, ∀ x, R x t ≤ k → x ∈ low R k L s := by
  obtain ⟨s, hs, hgap⟩ := (room ha hk hL (2 * C)).exists
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · have hq : Continuous (fun x => gauge k (R x s)) :=
      (continuous_const.max (hc s hs)).inv₀ (fun _ => (hk.trans_le (le_max_left _ _)).ne')
    exact (isClosed_le continuous_const hq).isCompact
  · intro x hx
    by_contra hn
    exact outside (hg x) hk hC hL (Or.inl (hsing x hn)) hs hgap hx
  · exact fun t ht x hx => inside (hf x) hk hC hs.1 ht hgap hx
-- END READER capture

-- BEGIN READER compact_route
theorem compact_route {F Ω : Set X} {A : X → ℝ}
    (ha : a < T) (hk : 0 < k) (hC : 0 ≤ C) (hL : k < L)
    (hg : ∀ x, Growth (R x) k C a T) (hf : ∀ x, Fall (R x) k C a T)
    (hc : ∀ t ∈ Ioo a T, Continuous (fun x => R x t))
    (hsing : ∀ x ∉ Ω, Tendsto (R x) (𝓝[<] T) atTop)
    (hreg : ∀ K, IsCompact K → K ⊆ Ω → ∀ ε > (0 : ℝ),
      ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, |R x t - A x| < ε)
    (hF : ∀ x ∈ F ∩ Ω, L ≤ A x) :
    ∀ᶠ t in 𝓝[<] T, ∀ x ∈ F, k < R x t := by
  obtain ⟨s, hs, hK, hΩ, hsub⟩ := capture ha hk hC hL hg hf hc hsing
  filter_upwards [Ico_mem_nhdsLT hs.2, hreg _ hK hΩ (L - k) (sub_pos.mpr hL)] with t ht he
  intro x hx
  by_contra! h
  have hm := hsub t ht x h
  linarith [(abs_lt.mp (he x hm)).1, hF x ⟨hx, hΩ hm⟩]
-- END READER compact_route

/-- At remaining time T - t the model has terminal reciprocal b. -/
def model (b C T t : ℝ) : ℝ := (b + C * (T - t))⁻¹

-- BEGIN READER model_growth
theorem model_growth {b : ℝ} (hb : 0 ≤ b) (hC : 0 < C) :
    Growth (model b C T) k C a T := by
  have hd (t) (ht : t ∈ Ioo a T) :
      HasDerivAt (model b C T) (C * model b C T t ^ 2) t := by
    have hp := add_pos_of_nonneg_of_pos hb (mul_pos hC (sub_pos.mpr ht.2))
    have h := ((((hasDerivAt_id' t).const_sub T).const_mul C).const_add b).inv hp.ne'
    unfold model
    simpa [Pi.inv_def, inv_pow, div_eq_mul_inv] using h
  exact ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt,
    fun t ht _ => ⟨_, hd t ht, le_rfl⟩⟩
-- END READER model_growth

-- BEGIN READER model_test
theorem model_test {b t : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hC : 0 < C) (ht : t < T) :
    k < model b C T t ↔ C * (T - t) < k⁻¹ - b := by
  have hp := add_pos_of_nonneg_of_pos hb (mul_pos hC (sub_pos.mpr ht))
  rw [model, ← inv_inv k, inv_lt_inv₀ (inv_pos.mpr hk) hp, inv_inv]
  constructor <;> intro h <;> linarith
-- END READER model_test

-- BEGIN READER two_worldlines
theorem two_worldlines {t : ℝ} (ht : t < T) :
    (1 < model (1 / 4) 2 T t ↔ T - t < 3 / 8) ∧
      (1 < model 0 2 T t ↔ T - t < 1 / 2) := by
  rw [model_test (by norm_num) (by norm_num) (by norm_num) ht,
      model_test (by norm_num) (by norm_num) (by norm_num) ht, inv_one]
  constructor <;> constructor <;> intro h <;> linarith
-- END READER two_worldlines

-- BEGIN READER mixed_plane
theorem mixed_plane {K S h d : ℝ} (hd : 0 < d) (hs : 1 / 2 ≤ h ^ 2 * S)
    (hm : h ^ 2 * K < d / 2) : ¬ d * S ≤ K := by
  intro hn
  have ha := mul_le_mul_of_nonneg_left hs hd.le
  have hb := mul_le_mul_of_nonneg_left hn (sq_nonneg h)
  linarith
-- END READER mixed_plane

end RicciFlow.Poincare.LateSlice

end

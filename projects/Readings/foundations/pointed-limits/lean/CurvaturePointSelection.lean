/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Selecting curvature marks before a finite singular time

We select first hitting times for any prescribed increasing levels and weighted maxima
at a Type II singularity. Compactness in space supplies the maxima; all temporal
estimates here use real analysis. The geometric compactness theorem enters afterwards.
-/

open Filter Set
open scoped Topology

namespace RicciFlow

/-- The norm of a jointly continuous field on a compact nonempty space has an attained
spatial maximum at each time. The maximum is continuous in time, including endpoints. -/
theorem continuousOn_spatial_max_norm {X M E : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [CompactSpace M] [Nonempty M] [NormedAddCommGroup E]
    {D : Set X} {F : X × M → E} (hF : ContinuousOn F (D ×ˢ univ)) :
    ContinuousOn (fun t => ⨆ x : M, ‖F (t, x)‖) D ∧
      ∀ t ∈ D, ∃ x : M, ‖F (t, x)‖ = ⨆ y : M, ‖F (t, y)‖ := by
  let G : C(D × M, E) :=
    ⟨fun z => F (z.1.1, z.2), hF.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.2, mem_univ _⟩)⟩
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    exact G.curry.continuous.norm.congr fun t => (G.curry t).norm_eq_iSup_norm
  · intro t ht
    let g := G.curry ⟨t, ht⟩
    obtain ⟨x, _, hx⟩ :=
      isCompact_univ.exists_isMaxOn univ_nonempty g.continuous.norm.continuousOn
    refine ⟨x, le_antisymm ?_ ?_⟩
    · change ‖g x‖ ≤ ⨆ y : M, ‖g y‖
      rw [← g.norm_eq_iSup_norm]
      exact g.norm_coe_le_norm x
    · apply ciSup_le
      exact fun y => hx (mem_univ y)

/-- On each compact slice the norm at an arbitrary point is at most its spatial supremum. -/
theorem norm_le_spatial_max {X M E : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [CompactSpace M] [Nonempty M] [NormedAddCommGroup E] {D : Set X} {F : X × M → E}
    (hF : ContinuousOn F (D ×ˢ univ)) {v : X} (hv : v ∈ D) (x : M) :
    ‖F (v, x)‖ ≤ ⨆ y : M, ‖F (v, y)‖ := by
  have hs : Continuous (fun y : M => ‖F (v, y)‖) :=
    (hF.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hv, mem_univ _⟩)).norm
  exact le_ciSup (isCompact_range hs).bddAbove x

/-- If a continuous profile on a finite half-open interval diverges along a sequence,
its times leave every earlier compact interval and converge to the terminal time. -/
theorem tendsto_terminal_time_of_values {K : ℝ → ℝ} {T : ℝ}
    (hK : ContinuousOn K (Ico 0 T)) {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Ico 0 T)
    (hq : Tendsto (fun i => K (t i)) atTop atTop) : Tendsto t atTop (𝓝 T) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases hneg : a < 0
    · exact Eventually.of_forall fun i => hneg.trans_le (ht i).1
    have ha0 : 0 ≤ a := le_of_not_gt hneg
    have hsub : Icc 0 a ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt ha⟩
    obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha0) (hK.mono hsub)
    filter_upwards [hq.eventually (eventually_gt_atTop (K u))] with i hi
    by_contra! h
    exact (not_lt_of_ge (hu ⟨(ht i).1, h⟩)) hi
  · intro a ha
    exact Eventually.of_forall fun i => (ht i).2.trans ha

end RicciFlow

namespace RicciFlow.CurvatureRecord

/-- The first time that a continuous profile reaches a prescribed level. Strict control
holds at every earlier time, including times before any chosen maximizing slab. -/
theorem exists_first_time {K : ℝ → ℝ} {T L : ℝ} (hK : ContinuousOn K (Ico 0 T))
    (hstart : K 0 < L) (hreach : ∃ v ∈ Ico 0 T, L ≤ K v) :
    ∃ t ∈ Ioo 0 T, K t = L ∧ ∀ u ∈ Ico 0 t, K u < L := by
  obtain ⟨v, hv, hvL⟩ := hreach
  have hc {u : ℝ} (hu : u ≤ v) : ContinuousOn K (Icc 0 u) :=
    hK.mono (fun _ hw => ⟨hw.1, hw.2.trans_lt (hu.trans_lt hv.2)⟩)
  have crosses {u : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hLu : L ≤ K u) :
      ∃ w ∈ Icc 0 u, K w = L :=
    intermediate_value_Icc hu0 (hc huv) ⟨hstart.le, hLu⟩
  obtain ⟨z, hz, hzL⟩ := crosses hv.1 le_rfl hvL
  let S := {u : Icc 0 v | K u = L}
  have hclosed : IsClosed S := isClosed_eq (hc le_rfl).domRestrict continuous_const
  obtain ⟨t, ht⟩ :=
    hclosed.isCompact.exists_isLeast (show S.Nonempty from ⟨⟨z, hz⟩, hzL⟩)
  have htL : K t = L := ht.1
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (by
    intro he
    exact hstart.ne (he ▸ htL))
  refine ⟨t, ⟨ht0, t.2.2.trans_lt hv.2⟩, htL, ?_⟩
  intro u hu
  by_contra! hLu
  obtain ⟨w, hw, hwL⟩ := crosses hu.1 (hu.2.le.trans t.2.2) hLu
  let w' : Icc 0 v := ⟨w, hw.1, hw.2.trans (hu.2.le.trans t.2.2)⟩
  have htw : (t : ℝ) ≤ w := ht.2 (show w' ∈ S from hwL)
  exact (not_lt_of_ge htw) (hw.2.trans_lt hu.2)

/-- Prescribe increasing curvature levels above the initial spatial maximum. A single
sequence of first hitting times and spatial maximizers realizes all the levels, tends to the
singular endpoint, and bounds the entire earlier spacetime region by the marked level. -/
theorem exists_first_spacetime_records {M E : Type*} [TopologicalSpace M] [CompactSpace M]
    [Nonempty M] [NormedAddCommGroup E] {T : ℝ} {F : ℝ × M → E}
    (hF : ContinuousOn F (Ico 0 T ×ˢ univ))
    (hunb : ∀ C : ℝ, ∃ v ∈ Ico 0 T, ∃ x : M, C < ‖F (v, x)‖)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hinc : StrictMono L)
    (hstart : (⨆ x : M, ‖F (0, x)‖) < L 0) :
    ∃ (t : ℕ → ℝ) (p : ℕ → M), StrictMono t ∧ Tendsto t atTop (𝓝 T) ∧
      ∀ i, t i ∈ Ioo 0 T ∧ ‖F (t i, p i)‖ = L i ∧
        (∀ x : M, ‖F (t i, x)‖ ≤ L i) ∧
        ∀ u ∈ Ico 0 (t i), ∀ x : M, ‖F (u, x)‖ < L i := by
  let K := fun u => ⨆ x : M, ‖F (u, x)‖
  obtain ⟨hc, hmax⟩ := continuousOn_spatial_max_norm hF
  have hle {v : ℝ} (hv : v ∈ Ico 0 T) (x : M) : ‖F (v, x)‖ ≤ K v :=
    norm_le_spatial_max hF hv x
  have hreach (i : ℕ) : ∃ v ∈ Ico 0 T, L i ≤ K v := by
    obtain ⟨v, hv, x, hx⟩ := hunb (L i)
    exact ⟨v, hv, hx.le.trans (hle hv x)⟩
  choose t ht hlevel hsmall using fun i : ℕ =>
    exists_first_time hc (hstart.trans_le (hinc.monotone (Nat.zero_le i))) (hreach i)
  choose p hp using fun i : ℕ => hmax (t i) ⟨(ht i).1.le, (ht i).2⟩
  have hmono : StrictMono t := by
    intro i j hij
    by_contra! hji
    rcases hji.eq_or_lt with he | hlt
    · have heq : L j = L i := (hlevel j).symm.trans (he ▸ hlevel i)
      exact (hinc hij).ne heq.symm
    · have hlt' := hsmall i (t j) ⟨(ht j).1.le, hlt⟩
      rw [hlevel j] at hlt'
      exact (hinc hij).not_gt hlt'
  have htT := tendsto_terminal_time_of_values hc (fun i => ⟨(ht i).1.le, (ht i).2⟩)
    (show Tendsto (fun i => K (t i)) atTop atTop from hL.congr (fun i => (hlevel i).symm))
  refine ⟨t, p, hmono, htT, fun i => ⟨ht i, (hp i).trans (hlevel i), ?_, ?_⟩⟩
  · exact fun x => (hle ⟨(ht i).1.le, (ht i).2⟩ x).trans_eq (hlevel i)
  · exact fun u hu x => (hle ⟨hu.1, hu.2.trans (ht i).2⟩ x).trans_lt (hsmall i u hu)

/-- A spatial record through time t controls the entire available backward interval after
rescaling by its positive height Q. The two closed endpoints are included. -/
theorem rescaled_backward_record {M : Type*} {f : ℝ → M → ℝ} {t Q s : ℝ} (hQ : 0 < Q)
    (hrecord : ∀ u ∈ Icc 0 t, ∀ x : M, f u x ≤ Q)
    (hs : s ∈ Icc (-(Q * t)) 0) :
    t + s / Q ∈ Icc 0 t ∧ ∀ x : M, f (t + s / Q) x / Q ≤ 1 := by
  have hl : -t ≤ s / Q := (le_div_iff₀ hQ).mpr (by simpa [neg_mul, mul_comm] using hs.1)
  have hr : s / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le
  have hu : t + s / Q ∈ Icc 0 t := ⟨by linarith, by linarith⟩
  exact ⟨hu, fun x => (div_le_one hQ).2 (hrecord _ hu x)⟩

end RicciFlow.CurvatureRecord

namespace RicciFlow.TypeII

/-- Unbounded weighted curvature at a finite endpoint produces an arbitrarily large
maximum with a strictly earlier cutoff. The maximum then controls all times up to the cutoff. -/
theorem exists_weighted_mark_above {K : ℝ → ℝ} {T : ℝ} (hK : ContinuousOn K (Ico 0 T))
    (hunb : ∀ C : ℝ, ∃ v ∈ Ico 0 T, C < (T - v) * K v) {B : ℝ} (hB : 0 < B) :
    ∃ U t : ℝ, 0 ≤ t ∧ t < U ∧ U < T ∧ B < (U - t) * K t ∧
      ∀ u ∈ Icc 0 U, (U - u) * K u ≤ (U - t) * K t := by
  obtain ⟨v, hv, hvB⟩ := hunb (2 * B)
  let U := (T + v) / 2
  have hvU : v < U := by dsimp [U]; linarith [hv.2]
  have hUT : U < T := by dsimp [U]; linarith [hv.2]
  have hsub : Icc 0 U ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt hUT⟩
  have hvI : v ∈ Icc 0 U := ⟨hv.1, hvU.le⟩
  have hc : ContinuousOn (fun u => (U - u) * K u) (Icc 0 U) :=
    (continuous_const.sub continuous_id).continuousOn.mul (hK.mono hsub)
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨v, hvI⟩ hc
  have hhalf : (U - v) * K v = ((T - v) * K v) / 2 := by dsimp [U]; ring
  have hvlarge : B < (U - v) * K v := by rw [hhalf]; linarith
  have hlarge : B < (U - t) * K t := hvlarge.trans_le (hmax hvI)
  have htU : t < U := lt_of_le_of_ne ht.2 (by
    rintro rfl
    simp at hlarge
    linarith)
  exact ⟨U, t, ht.1, htU, hUT, hlarge, fun _ hu => hmax hu⟩

/-- A sequence of weighted maxima tending to infinity must run out to the singular time.
Both the spatial maximum and the time available backwards in curvature units diverge. -/
theorem limits_of_weighted_marks {K : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hK : ContinuousOn K (Ico 0 T)) {t U : ℕ → ℝ}
    (ht : ∀ i, t i ∈ Ico 0 (U i)) (hU : ∀ i, U i < T)
    (hpos : ∀ i, 0 ≤ K (t i))
    (hL : Tendsto (fun i => (U i - t i) * K (t i)) atTop atTop) :
    Tendsto (fun i => K (t i)) atTop atTop ∧ Tendsto t atTop (𝓝 T) ∧
      Tendsto (fun i => t i * K (t i)) atTop atTop := by
  have hq : Tendsto (fun i => K (t i)) atTop atTop := by
    refine tendsto_atTop.2 fun C => ?_
    filter_upwards [hL.eventually_ge_atTop (T * C)] with i hi
    have hspan : U i - t i ≤ T := by linarith [(ht i).1, hU i]
    exact (le_of_mul_le_mul_left (hi.trans (mul_le_mul_of_nonneg_right hspan (hpos i))) hT)
  have htT := tendsto_terminal_time_of_values hK
    (fun i => ⟨(ht i).1, (ht i).2.trans (hU i)⟩) hq
  exact ⟨hq, htT, htT.pos_mul_atTop hT hq⟩

/-- At a weighted maximum with rescaled distance L to the cutoff, the whole curvature
profile obeys K(t+s/Q)/Q ≤ L/(L-s), while the original time lies in the cutoff interval. -/
theorem bound_at_rescaled_time {K : ℝ → ℝ} {U t s : ℝ} (hQ : 0 < K t)
    (hmax : ∀ u ∈ Icc 0 U, (U - u) * K u ≤ (U - t) * K t)
    (hleft : 0 ≤ t + s / K t) (hs : s < (U - t) * K t) :
    K (t + s / K t) / K t ≤ ((U - t) * K t) / ((U - t) * K t - s) := by
  have hur : s / K t < U - t := (div_lt_iff₀ hQ).mpr hs
  have hbound := hmax (t + s / K t) ⟨hleft, by linarith⟩
  have hid : (U - (t + s / K t)) * K t = (U - t) * K t - s := by
    field_simp
    ring
  apply (div_le_div_iff₀ hQ (sub_pos.mpr hs)).mpr
  rw [← hid]
  nlinarith [mul_le_mul_of_nonneg_right hbound hQ.le]

/-- The rescaled profile on a fixed two-sided interval is eventually at most 1 + ε.
The same index works for the entire interval. -/
theorem eventually_on_two_sided_window {K : ℝ → ℝ} {t U : ℕ → ℝ}
    (hQ : ∀ i, 0 < K (t i))
    (hmax : ∀ i u, u ∈ Icc 0 (U i) → (U i - u) * K u ≤ (U i - t i) * K (t i))
    (hback : Tendsto (fun i => t i * K (t i)) atTop atTop)
    (hforward : Tendsto (fun i => (U i - t i) * K (t i)) atTop atTop)
    {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (-A) A, t i + s / K (t i) ∈ Ioo 0 (U i) ∧
      K (t i + s / K (t i)) / K (t i) ≤ 1 + ε := by
  filter_upwards [hback.eventually (eventually_gt_atTop A),
    hforward.eventually (eventually_gt_atTop (A + A / ε))] with i hi hL
  intro s hs
  set L := (U i - t i) * K (t i)
  change A + A / ε < L at hL
  have hsL : s < L := by linarith [hs.2, div_nonneg hA hε.le]
  have hleft : 0 < t i + s / K (t i) := by
    have h : -(t i) < s / K (t i) := (lt_div_iff₀ (hQ i)).mpr (by
      change A < t i * K (t i) at hi
      linarith [hs.1, neg_mul (t i) (K (t i))])
    linarith
  have hu : s / K (t i) < U i - t i := (div_lt_iff₀ (hQ i)).mpr hsL
  refine ⟨⟨hleft, by linarith⟩, ?_⟩
  apply (bound_at_rescaled_time (hQ i) (hmax i) hleft.le hsL).trans
  change L / (L - s) ≤ 1 + ε
  apply (div_le_iff₀ (sub_pos.mpr hsL)).mpr
  have hgap : A / ε < L - A := by linarith
  have hmul := (div_lt_iff₀ hε).mp hgap
  nlinarith [mul_le_mul_of_nonneg_right hs.2 hε.le, hs.2]

/-- Starting only with unbounded (T-t)K(t), select marks tending to T whose curvature
scales diverge and which give uniform control on every compact rescaled time interval. -/
theorem exists_marks_with_two_sided_control {K : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hK : ContinuousOn K (Ico 0 T))
    (hunb : ∀ C : ℝ, ∃ v ∈ Ico 0 T, C < (T - v) * K v) :
    ∃ t U : ℕ → ℝ, (∀ i, t i ∈ Ico 0 (U i) ∧ U i < T ∧ 0 < K (t i)) ∧
      Tendsto t atTop (𝓝 T) ∧ Tendsto (fun i => K (t i)) atTop atTop ∧
      Tendsto (fun i => (U i - t i) * K (t i)) atTop atTop ∧
      ∀ A ε : ℝ, 0 ≤ A → 0 < ε →
        ∀ᶠ i in atTop, ∀ s ∈ Icc (-A) A, t i + s / K (t i) ∈ Ioo 0 (U i) ∧
          K (t i + s / K (t i)) / K (t i) ≤ 1 + ε := by
  choose U t h0 hlt hUT hlarge hmax using fun i : ℕ =>
    exists_weighted_mark_above hK hunb (B := (i : ℝ) + 1) (by positivity)
  have hQ (i : ℕ) : 0 < K (t i) := by
    have hpos : 0 < (U i - t i) * K (t i) := lt_trans (by positivity) (hlarge i)
    exact pos_of_mul_pos_right hpos (sub_pos.mpr (hlt i)).le
  have ht (i : ℕ) : t i ∈ Ico 0 (U i) := ⟨h0 i, hlt i⟩
  have hL : Tendsto (fun i => (U i - t i) * K (t i)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ)) _ tendsto_natCast_atTop_atTop
    intro i
    linarith [hlarge i]
  obtain ⟨hscale, htT, hback⟩ := limits_of_weighted_marks hT hK ht hUT (fun i => (hQ i).le) hL
  exact ⟨t, U, fun i => ⟨ht i, hUT i, hQ i⟩, htT, hscale, hL,
    fun _ _ hA hε => eventually_on_two_sided_window hQ hmax hback hL hA hε⟩

/-- The weighted time argument applied to a jointly continuous profile on space and time.
The scale at each selected point is its actual value, and the bound holds everywhere in space. -/
theorem exists_spacetime_marks {M E : Type*} [TopologicalSpace M] [CompactSpace M]
    [Nonempty M] [NormedAddCommGroup E] {T : ℝ} (hT : 0 < T) {F : ℝ × M → E}
    (hF : ContinuousOn F (Ico 0 T ×ˢ univ))
    (hunb : ∀ C : ℝ, ∃ v ∈ Ico 0 T, ∃ x : M, C < (T - v) * ‖F (v, x)‖) :
    ∃ (t U : ℕ → ℝ) (p : ℕ → M) (Q : ℕ → ℝ),
      (∀ i, t i ∈ Ico 0 (U i) ∧ U i < T ∧ Q i = ‖F (t i, p i)‖ ∧
        0 < Q i ∧ ∀ x : M, ‖F (t i, x)‖ ≤ Q i) ∧
      Tendsto t atTop (𝓝 T) ∧ Tendsto Q atTop atTop ∧
      Tendsto (fun i => (U i - t i) * Q i) atTop atTop ∧
      ∀ A ε : ℝ, 0 ≤ A → 0 < ε → ∀ᶠ i in atTop, ∀ s ∈ Icc (-A) A,
        t i + s / Q i ∈ Ioo 0 (U i) ∧
          ∀ x : M, ‖F (t i + s / Q i, x)‖ / Q i ≤ 1 + ε := by
  let K := fun v => ⨆ x : M, ‖F (v, x)‖
  obtain ⟨hc, hpeak⟩ := continuousOn_spatial_max_norm hF
  have hle {v : ℝ} (hv : v ∈ Ico 0 T) (x : M) : ‖F (v, x)‖ ≤ K v :=
    norm_le_spatial_max hF hv x
  have hKu (C : ℝ) : ∃ v ∈ Ico 0 T, C < (T - v) * K v := by
    obtain ⟨v, hv, x, hx⟩ := hunb C
    exact ⟨v, hv, hx.trans_le (mul_le_mul_of_nonneg_left (hle hv x) (sub_pos.mpr hv.2).le)⟩
  obtain ⟨t, U, hsel, ht, hQ, hL, hw⟩ := exists_marks_with_two_sided_control hT hc hKu
  have htime (i : ℕ) : t i ∈ Ico 0 T := ⟨(hsel i).1.1, (hsel i).1.2.trans (hsel i).2.1⟩
  choose p hp using fun i : ℕ => hpeak (t i) (htime i)
  refine ⟨t, U, p, fun i => K (t i), ?_, ht, hQ, hL, ?_⟩
  · exact fun i => ⟨(hsel i).1, (hsel i).2.1, (hp i).symm, (hsel i).2.2, hle (htime i)⟩
  · intro A ε hA hε
    filter_upwards [hw A ε hA hε] with i hi
    intro s hs
    obtain ⟨hu, huq⟩ := hi s hs
    refine ⟨hu, fun x => ?_⟩
    have hval := hle ⟨hu.1.le, hu.2.trans (hsel i).2.1⟩ x
    exact (div_le_div_of_nonneg_right hval (hsel i).2.2.le).trans huq

end RicciFlow.TypeII

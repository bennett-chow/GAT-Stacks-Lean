/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# An antitone boundary estimate

A vanishing derivative error and the limiting boundary slope control the
antitone part of the derivative. This scalar lemma applies to weighted entropy
pairings without assuming a limiting derivative or a gradient asymptotic.
-/

namespace RicciFlow.Analysis

open Set Filter
open scoped Topology

/-- If the derivative of `H` is an antitone term plus an error tending to zero,
then the antitone term is at most the limiting slope of `H` at the left endpoint.
No limit of the derivative itself is assumed. -/
theorem antitone_le_of_derivative_add_error
    {H V E : ℝ → ℝ} {T L : ℝ}
    (hH : ContinuousOn H (Icc 0 T)) (hH0 : H 0 = 0)
    (hderiv : ∀ x ∈ Ioo 0 T, HasDerivAt H (V x + E x) x)
    (hV : AntitoneOn V (Ioo 0 T))
    (hquot : Tendsto (fun x => H x / x) (𝓝[>] 0) (𝓝 L))
    (hE : Tendsto E (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ioo 0 T) : V t ≤ L := by
  by_contra! hfail
  let ε : ℝ := (V t - L) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), H x / x < L + ε ∧ -ε < E x :=
    (hquot.eventually (gt_mem_nhds (by linarith))).and
      (hE.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨b, hb, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  let δ : ℝ := min b t / 2
  have hδ : 0 < δ := by dsimp [δ]; exact half_pos (lt_min hb ht.1)
  have hδb : δ < b := by
    exact lt_of_lt_of_le (half_lt_self (lt_min hb ht.1)) (min_le_left b t)
  have hδt : δ < t := by
    exact lt_of_lt_of_le (half_lt_self (lt_min hb ht.1)) (min_le_right b t)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H (fun x => V x + E x)
    hδ (hH.mono (Icc_subset_Icc le_rfl (le_of_lt (hδt.trans ht.2))))
    (fun x hx => hderiv x ⟨hx.1, hx.2.trans (hδt.trans ht.2)⟩)
  have horder : V t ≤ V ξ :=
    hV ⟨hξ.1, hξ.2.trans (hδt.trans ht.2)⟩ ht (le_of_lt (hξ.2.trans hδt))
  have hq := (hball ⟨hδ, hδb⟩).1
  have he := (hball ⟨hξ.1, hξ.2.trans hδb⟩).2
  simp only [hH0, sub_zero] at hslope
  dsimp [ε] at hq he
  linarith

/-- The antitone term actually tends to the limiting boundary slope. The
positive interval length prevents an empty derivative and monotonicity domain.
Neither continuity of `V` nor a limiting derivative of `H` is assumed. -/
theorem tendsto_antitone_of_derivative_add_error
    {H V E : ℝ → ℝ} {T L : ℝ} (hT : 0 < T)
    (hH : ContinuousOn H (Icc 0 T)) (hH0 : H 0 = 0)
    (hderiv : ∀ x ∈ Ioo 0 T, HasDerivAt H (V x + E x) x)
    (hV : AntitoneOn V (Ioo 0 T))
    (hquot : Tendsto (fun x => H x / x) (𝓝[>] 0) (𝓝 L))
    (hE : Tendsto E (𝓝[>] 0) (𝓝 0)) :
    Tendsto V (𝓝[>] 0) (𝓝 L) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    let ε : ℝ := (L - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), L - ε < H x / x ∧ E x < ε :=
      (hquot.eventually (lt_mem_nhds (by linarith))).and
        (hE.eventually (gt_mem_nhds hε))
    obtain ⟨b, hb, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    let δ : ℝ := min b T / 2
    have hδ : 0 < δ := by dsimp [δ]; exact half_pos (lt_min hb hT)
    have hδb : δ < b :=
      lt_of_lt_of_le (half_lt_self (lt_min hb hT)) (min_le_left b T)
    have hδT : δ < T :=
      lt_of_lt_of_le (half_lt_self (lt_min hb hT)) (min_le_right b T)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H (fun x => V x + E x)
      hδ (hH.mono (Icc_subset_Icc le_rfl hδT.le))
      (fun x hx => hderiv x ⟨hx.1, hx.2.trans hδT⟩)
    have hq := (hball ⟨hδ, hδb⟩).1
    have he := (hball ⟨hξ.1, hξ.2.trans hδb⟩).2
    simp only [hH0, sub_zero] at hslope
    have haξ : a < V ξ := by dsimp [ε] at hq he; linarith
    filter_upwards [Ioo_mem_nhdsGT hξ.1] with x hx
    exact haξ.trans_le (hV ⟨hx.1, hx.2.trans (hξ.2.trans hδT)⟩
      ⟨hξ.1, hξ.2.trans hδT⟩ hx.2.le)
  · intro b hb
    filter_upwards [Ioo_mem_nhdsGT hT] with x hx
    exact (antitone_le_of_derivative_add_error hH hH0 hderiv hV hquot hE hx).trans_lt hb

end RicciFlow.Analysis

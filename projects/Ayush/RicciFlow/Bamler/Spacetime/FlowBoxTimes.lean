/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.SliceTopology

/-!
# The time interval of the flow box over an unscathed parabolic neighbourhood

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.1,
Definition 9.6. Lane FB-4 of the flow-box plan (scout S-FLOWBOX) toward the named hypothesis
`UnscathedChartRealizationK` (`Bamler.MetricFlow.ChartRealization`): the time interval `J` over
which the slice ball `B(x, A)` of an unscathed `P(x; A, -T⁻, T⁺)`, `T⁻, T⁺ ≥ 0`, is flowed along
`∂_𝔱` (the convex hull sketched in the module docstring of `ChartRealization`).

## Main result

- `IsUnscathed.exists_flowBoxTimes`: with `ε > 0` from
  `IsUnscathed.exists_pos_forall_survival_near`, the hull of the open window
  `(t - T⁻, t + T⁺) ∩ I` and of `(t - ε, t + ε) ∩ I` is
  `J = (t - max T⁻ ε, t + max T⁺ ε) ∩ I` (both open intervals contain `t`). It is an interval,
  relatively open in `I`, a neighbourhood of `t` in `I`, it contains the open window, and every
  point of `B(x, A)` survives until every time of `J`: a time of `J` lies within `ε` of `t` or in
  the closed window `[t - T⁻, t + T⁺]`. These are the fields `nhdsWithin_time` and `window` of
  `RegularChart.IsChartOver` for a chart with time interval `J`.

The edge cases of the scout's risk 8 and of R-CRKW's B4 are all covered by the formula: `t` at an
end of `I` (then `J` ends there too, and `t ∈ J` by the `ε` part), `T⁻ = 0` or `T⁺ = 0` (the window
then misses `t`, the `ε` part does not), and a window reaching beyond an end of `I` (the window is
intersected with `I`; an attained end of `I` inside the window lies in `J`).
-/

open Set Filter Topology

noncomputable section

namespace RicciFlow.Geometry.RicciFlowSpacetime

universe u

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {𝓢 : RicciFlowSpacetime I 𝓜}

/-- **The time interval of the flow box** (lane FB-4): if `P(x; A, -T⁻, T⁺)` is unscathed with
`T⁻, T⁺ ≥ 0`, there is an interval `J ⊆ I`, relatively open in `I`, containing `t = t(x)` and
the open window `(t - T⁻, t + T⁺) ∩ I`, a neighbourhood of `t` in `I`, such that every point of
the slice ball `B(x, A)` survives until every time of `J`. (Take
`J = (t - max T⁻ ε, t + max T⁺ ε) ∩ I` with `ε` from `exists_pos_forall_survival_near`.) -/
theorem IsUnscathed.exists_flowBoxTimes {x : 𝓜} {A Tm Tp : ℝ} (h : 𝓢.IsUnscathed x A Tm Tp)
    (hm : 0 ≤ Tm) (hp : 0 ≤ Tp) :
    ∃ J : Set ℝ, J.OrdConnected ∧ J ⊆ I ∧ (∀ r ∈ J, J ∈ 𝓝[I] r) ∧ 𝓢.time x ∈ J ∧
      J ∈ 𝓝[I] (𝓢.time x) ∧ Ioo (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ I ⊆ J ∧
      ∀ z ∈ 𝓢.sliceBall x A, J ⊆ 𝓢.survivalTimes z := by
  obtain ⟨ε, hε, hεs⟩ := h.exists_pos_forall_survival_near
  set t := 𝓢.time x with ht
  have htI : t ∈ I := 𝓢.time_mem x
  refine ⟨Ioo (t - max Tm ε) (t + max Tp ε) ∩ I, ordConnected_Ioo.inter 𝓢.ordConnected,
    inter_subset_right, fun r hr => mem_nhdsWithin.2 ⟨_, isOpen_Ioo, hr.1, subset_rfl⟩, ?_, ?_,
    ?_, ?_⟩
  · exact ⟨⟨by linarith [le_max_right Tm ε], by linarith [le_max_right Tp ε]⟩, htI⟩
  · exact mem_nhdsWithin.2 ⟨_, isOpen_Ioo,
      ⟨by linarith [le_max_right Tm ε], by linarith [le_max_right Tp ε]⟩, subset_rfl⟩
  · rintro r ⟨⟨hr₁, hr₂⟩, hrI⟩
    exact ⟨⟨by linarith [le_max_left Tm ε], by linarith [le_max_left Tp ε]⟩, hrI⟩
  · rintro z hz r ⟨⟨hr₁, hr₂⟩, hrI⟩
    by_cases hnear : r ∈ Ioo (t - ε) (t + ε)
    · exact hεs z hz ⟨hnear, hrI⟩
    refine h.2 z hz ⟨⟨?_, ?_⟩, hrI⟩
    · rcases le_total r t with hrt | hrt
      · rcases le_total Tm ε with hTε | hTε
        · rw [max_eq_right hTε] at hr₁
          exact absurd ⟨hr₁, by linarith⟩ hnear
        · rw [max_eq_left hTε] at hr₁
          exact hr₁.le
      · linarith
    · rcases le_total t r with htr | htr
      · rcases le_total Tp ε with hTε | hTε
        · rw [max_eq_right hTε] at hr₂
          exact absurd ⟨by linarith, hr₂⟩ hnear
        · rw [max_eq_left hTε] at hr₂
          exact hr₂.le
      · linarith

end RicciFlow.Geometry.RicciFlowSpacetime

end

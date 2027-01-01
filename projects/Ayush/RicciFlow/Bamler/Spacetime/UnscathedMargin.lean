/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.FlowBox

/-!
# A survival margin below unscathed parabolic neighbourhoods

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition 9.6
and the hypothesis of Proposition 9.19. Lane A1 of the flow-box plan (scout S-FLOWBOX §6; R-CRK's
review of IC-43, advisory A1): an unscathed `P(x; A, -T⁻, T⁺)` stays unscathed, at any smaller
radius `A' < A`, for a strictly larger `T⁻`. This removes the cost "the window reaches strictly
below `t₁`" from the chart bridge to Proposition 9.19(a)
(`Bamler.MetricFlow.RegularChart.exists_kernelSpeedChart_of_unscathed_of_le`).

## Main results

- `IsUnscathed.exists_margin_of_nonneg`: if `P(x; A, -T⁻, T⁺)` is unscathed with `T^± ≥ 0` and
  `A' < A`, then `P(x; A', -T', T⁺)` is unscathed for some `T' > T⁻`.
- `IsUnscathed.exists_margin`: the same for `T⁺ = 0` and every real `T⁻`.

No hypothesis on earlier times of `I` is needed: if no time of `I` lies below `t - T⁻`, a larger
window adds no time of `I`. The proof: the closure of `B(x, A')` in `𝓜_t` is compact and lies in
`B(x, A)` (`IsUnscathed.isCompact_closure_of_lt`); each of its points `z` survives until
`t₁ = t - T⁻`; an atlas chart through `z(t₁)` has a chart interval containing
`(t₁ - ε, t₁ + ε) ∩ I`, and the flow-box representation (`exists_flowBoxRep_of_mem_range`) gives
a neighbourhood of `z` in `𝓜_t` all of whose points survive on that chart interval; finitely many
such neighbourhoods cover the closure.

The window end `t + T⁺` gets no margin here, and none is claimed: for `T⁺ > 0` and `T⁻ < 0` the
statement fails (a window `[t - T⁻, t + T⁺]` above `sup I` asks for no survival, a larger one may).
-/

open Set Filter Topology

noncomputable section

namespace RicciFlow.Geometry.RicciFlowSpacetime

universe u

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {𝓢 : RicciFlowSpacetime I 𝓜}

/-- **A survival margin below an unscathed neighbourhood** (lane A1). If `P(x; A, -T⁻, T⁺)` is
unscathed with `T⁻, T⁺ ≥ 0` and `A' < A`, then `P(x; A', -T', T⁺)` is unscathed for some
`T' > T⁻`: every point of `B(x, A')` survives on `[t - T', t + T⁺] ∩ I`, `t = t(x)`. -/
theorem IsUnscathed.exists_margin_of_nonneg {x : 𝓜} {A T Tp A' : ℝ}
    (h : 𝓢.IsUnscathed x A T Tp) (hT : 0 ≤ T) (hTp : 0 ≤ Tp) (hA' : A' < A) :
    ∃ T' > T, 𝓢.IsUnscathed x A' T' Tp := by
  obtain ⟨hK, hKA⟩ := h.isCompact_closure_of_lt hA'
  have htI : 𝓢.time x ∈ I := 𝓢.time_mem x
  -- a uniform margin `δ` on the compact closure of `B(x, A')`
  suffices H : ∃ δ > 0, ∀ y ∈ closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x A'),
      (y : 𝓜) ∈ 𝓢.sliceBall x A →
        Icc (𝓢.time x - T - δ) (𝓢.time x + Tp) ∩ I ⊆ 𝓢.survivalTimes y by
    obtain ⟨δ, hδ, hδK⟩ := H
    refine ⟨T + δ, by linarith, hK, fun y hy r hr => ?_⟩
    have hy' : (⟨y, hy.1⟩ : 𝓢.slice (𝓢.time x)) ∈
        closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x A') := subset_closure hy
    exact hδK _ hy' (𝓢.sliceBall_mono x hA'.le hy)
      ⟨⟨by linarith [hr.1.1], hr.1.2⟩, hr.2⟩
  -- below the window: times of `I` under `t - T⁻`
  have hwin : ∀ (y : 𝓜) (hy : y ∈ 𝓢.sliceBall x A) (δ : ℝ) (hb : ∀ r ∈ I, r < 𝓢.time x - T →
      𝓢.time x - T - δ ≤ r → r ∈ 𝓢.survivalTimes y),
      Icc (𝓢.time x - T - δ) (𝓢.time x + Tp) ∩ I ⊆ 𝓢.survivalTimes y := by
    intro y hy δ hb r ⟨⟨hr₁, hr₂⟩, hrI⟩
    rcases lt_or_ge r (𝓢.time x - T) with hr | hr
    · exact hb r hrI hr hr₁
    · exact h.2 y hy ⟨⟨hr, hr₂⟩, hrI⟩
  by_cases ht₁ : 𝓢.time x - T ∈ I
  swap
  · -- no time of `I` lies below `t - T⁻`
    refine ⟨1, one_pos, fun y _ hyA => hwin y hyA 1 fun r hrI hr _ => absurd ?_ ht₁⟩
    exact 𝓢.ordConnected.out hrI htI ⟨hr.le, by linarith⟩
  refine hK.induction_on
    (p := fun K => ∃ δ > 0, ∀ y ∈ K, (y : 𝓜) ∈ 𝓢.sliceBall x A →
      Icc (𝓢.time x - T - δ) (𝓢.time x + Tp) ∩ I ⊆ 𝓢.survivalTimes y)
    ⟨1, one_pos, fun _ hy => hy.elim⟩
    (fun K K' hKK' ⟨δ, hδ, hK'⟩ => ⟨δ, hδ, fun y hy => hK' y (hKK' hy)⟩)
    (fun K K' ⟨δ, hδ, h₁⟩ ⟨δ', hδ', h₂⟩ => ?_) fun z hz => ?_
  · refine ⟨min δ δ', lt_min hδ hδ', fun y hy hyA => ?_⟩
    rcases hy with hy | hy
    · exact (inter_subset_inter_left _ (Icc_subset_Icc (by linarith [min_le_left δ δ'])
        le_rfl)).trans (h₁ y hy hyA)
    · exact (inter_subset_inter_left _ (Icc_subset_Icc (by linarith [min_le_right δ δ'])
        le_rfl)).trans (h₂ y hy hyA)
  · -- the local step at `z`, through an atlas chart at `z(t - T⁻)`
    have hzA : (z : 𝓜) ∈ 𝓢.sliceBall x A := hKA hz
    have hzt : 𝓢.time z = 𝓢.time x := z.2
    have ht₁z : 𝓢.time x - T ∈ 𝓢.survivalTimes z :=
      h.2 z hzA ⟨⟨le_rfl, by linarith⟩, ht₁⟩
    have hJ : uIcc (𝓢.time x) (𝓢.time x - T) ⊆ 𝓢.survivalTimes z := fun r hr =>
      mem_survivalTimes_of_mem_uIcc ht₁z (by rw [hzt]; exact hr)
    obtain ⟨φ, hφ, ⟨b, ⟨s, hs⟩⟩, hb⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint z (𝓢.time x - T))
    obtain rfl : s = 𝓢.time x - T := (φ.time_eq_of_apply_eq hb).symm.trans
      (𝓢.time_survivalPoint ht₁z)
    obtain ⟨U, -, hUo, hzU, θ, -, hrep⟩ := exists_flowBoxRep_of_mem_range
      (S := 𝓢.slice (𝓢.time x)) subset_rfl (by rw [Subtype.coe_preimage_self]; exact isOpen_univ)
      ordConnected_uIcc left_mem_uIcc (y₀ := z) z.2 hJ right_mem_uIcc hφ ⟨_, hb⟩
    obtain ⟨ε, hε, hεφ⟩ := Metric.mem_nhdsWithin_iff.1 (φ.times_mem_nhdsWithin _ hs)
    refine ⟨((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' U, mem_nhdsWithin_of_mem_nhds
      (hUo.mem_nhds hzU), ε / 2, half_pos hε, fun y hyU hyA => hwin y hyA _ ?_⟩
    intro r hrI hr hr'
    have hrφ : r ∈ φ.times := hεφ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith, hrI⟩
    exact (hrep y hyU r hrφ).1

/-- **A survival margin below an unscathed backward neighbourhood** (lane A1, the form used by
the bridge to Proposition 9.19(a)). If `P(x; A, -T)` is unscathed and `A' < A`, then
`P(x; A', -T')` is unscathed for some `T' > T`. (For `T < 0` the window `[t - T, t]` is empty and
`T' = T/2` works.) -/
theorem IsUnscathed.exists_margin {x : 𝓜} {A T A' : ℝ} (h : 𝓢.IsUnscathed x A T 0)
    (hA' : A' < A) : ∃ T' > T, 𝓢.IsUnscathed x A' T' 0 := by
  rcases le_or_gt 0 T with hT | hT
  · exact h.exists_margin_of_nonneg hT le_rfl hA'
  · refine ⟨T / 2, by linarith, (h.mono hA'.le le_rfl le_rfl).1, fun y _ r hr => ?_⟩
    exact absurd hr.1.2 (by linarith [hr.1.1])

end RicciFlow.Geometry.RicciFlowSpacetime

end

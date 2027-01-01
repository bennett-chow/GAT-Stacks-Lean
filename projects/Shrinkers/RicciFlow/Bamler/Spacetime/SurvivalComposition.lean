/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.FlowBox
/-! # Composition and change of base point along canonical worldlines -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace RicciFlow.Geometry.RicciFlowSpacetime
universe u
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  {𝓢 : RicciFlowSpacetime I 𝓜}

/-- Survival reverses along the same canonical worldline. -/
theorem SurvivesTo.symm {x y : 𝓜} {t : ℝ} (h : 𝓢.SurvivesTo x t y) :
    𝓢.SurvivesTo y (𝓢.time x) x := by
  have htime := h.time_eq
  obtain ⟨γ, hγ, hx, hy⟩ := h
  refine ⟨γ, ?_, ?_, hx⟩
  · rw [htime, uIcc_comm]
    exact hγ
  · simpa only [htime] using hy

/-- Survival composes through an intermediate point, in either time direction. -/
theorem SurvivesTo.trans {x y z : 𝓜} {t s : ℝ}
    (hxy : 𝓢.SurvivesTo x t y) (hyz : 𝓢.SurvivesTo y s z) :
    𝓢.SurvivesTo x s z := by
  classical
  have hopen {w : 𝓜} {τ : ℝ} (hτ : τ ∈ 𝓢.survivalTimes w) :
      𝓢.survivalTimes w ∈ 𝓝[I] τ := by
    obtain ⟨φ, hφ, ⟨c, ⟨τ', hτ'⟩⟩, hc⟩ :=
      𝓢.exists_mem_range (𝓢.survivalPoint w τ)
    obtain rfl : τ' = τ := (φ.time_eq_of_apply_eq hc).symm.trans
      (𝓢.time_survivalPoint hτ)
    exact Filter.mem_of_superset (φ.times_mem_nhdsWithin _ hτ')
      (times_subset_survivalTimes hφ hτ' hc.symm)
  have hyt : t ∈ 𝓢.survivalTimes y := hxy.time_eq ▸ 𝓢.time_mem_survivalTimes y
  have heq : EqOn (𝓢.survivalPoint x) (𝓢.survivalPoint y)
      (𝓢.survivalTimes x ∩ 𝓢.survivalTimes y) := by
    apply ((𝓢.isWorldlineOn_survivalPoint_survivalTimes x).mono inter_subset_left).eqOn
      (((𝓢.ordConnected_survivalTimes x).inter
        (𝓢.ordConnected_survivalTimes y)).isPreconnected)
      ((𝓢.isWorldlineOn_survivalPoint_survivalTimes y).mono inter_subset_right)
      (show t ∈ _ from ⟨hxy.mem_survivalTimes, hyt⟩)
    rw [hxy.survivalPoint_eq, ← hxy.time_eq, 𝓢.survivalPoint_time]
  have hcover : uIcc (𝓢.time x) s ⊆ 𝓢.survivalTimes x ∪ 𝓢.survivalTimes y := by
    intro τ hτ
    rcases (uIcc_subset_uIcc_union_uIcc (b := t)) hτ with hτ | hτ
    · exact Or.inl (mem_survivalTimes_of_mem_uIcc hxy.mem_survivalTimes hτ)
    · exact Or.inr (mem_survivalTimes_of_mem_uIcc hyz.mem_survivalTimes
        (by simpa only [hxy.time_eq] using hτ))
  have hI : uIcc (𝓢.time x) s ⊆ I :=
    𝓢.ordConnected.uIcc_subset (𝓢.time_mem x) hyz.mem_interval
  let γ : ℝ → 𝓜 := fun τ => if τ ∈ 𝓢.survivalTimes x then
    𝓢.survivalPoint x τ else 𝓢.survivalPoint y τ
  have hγ : 𝓢.IsWorldlineOn γ (uIcc (𝓢.time x) s) := by
    intro τ hτ
    by_cases hxτ : τ ∈ 𝓢.survivalTimes x
    · have hnear := nhdsWithin_mono τ hI (hopen hxτ)
      have hle : 𝓝[uIcc (𝓢.time x) s] τ ≤ 𝓝[𝓢.survivalTimes x] τ :=
        nhdsWithin_le_of_mem hnear
      obtain ⟨φ, hφ, c, hc⟩ := 𝓢.isWorldlineOn_survivalPoint_survivalTimes x τ hxτ
      refine ⟨φ, hφ, c, ?_⟩
      filter_upwards [hle hc, hnear] with ρ ⟨hρ, e⟩ hxρ
      exact ⟨hρ, by simpa only [γ, ite_eq_left hxρ] using e⟩
    · have hyτ := (hcover hτ).resolve_left hxτ
      have hnear := nhdsWithin_mono τ hI (hopen hyτ)
      have hle : 𝓝[uIcc (𝓢.time x) s] τ ≤ 𝓝[𝓢.survivalTimes y] τ :=
        nhdsWithin_le_of_mem hnear
      obtain ⟨φ, hφ, c, hc⟩ := 𝓢.isWorldlineOn_survivalPoint_survivalTimes y τ hyτ
      refine ⟨φ, hφ, c, ?_⟩
      filter_upwards [hle hc, hnear] with ρ ⟨hρ, e⟩ hyρ
      refine ⟨hρ, ?_⟩
      by_cases hxρ : ρ ∈ 𝓢.survivalTimes x
      · simpa only [γ, ite_eq_left hxρ] using (heq ⟨hxρ, hyρ⟩).trans e
      · simpa only [γ, ite_eq_right hxρ] using e
  refine ⟨γ, hγ, ?_, ?_⟩
  · simp only [γ, ite_eq_left (𝓢.time_mem_survivalTimes x), 𝓢.survivalPoint_time]
  · by_cases hxs : s ∈ 𝓢.survivalTimes x
    · simpa only [γ, ite_eq_left hxs] using
        (heq ⟨hxs, hyz.mem_survivalTimes⟩).trans hyz.survivalPoint_eq
    · simpa only [γ, ite_eq_right hxs] using hyz.survivalPoint_eq

/-- Changing the base point along a worldline preserves its maximal survival domain. -/
theorem SurvivesTo.survivalTimes_eq {x y : 𝓜} {t : ℝ}
    (h : 𝓢.SurvivesTo x t y) : 𝓢.survivalTimes y = 𝓢.survivalTimes x := by
  ext s
  constructor
  · rintro ⟨z, hz⟩
    exact (h.trans hz).mem_survivalTimes
  · rintro ⟨z, hz⟩
    exact (h.symm.trans hz).mem_survivalTimes

/-- Canonical survival maps compose at admitted times. -/
theorem survivalPoint_survivalPoint {x : 𝓜} {t s : ℝ}
    (ht : t ∈ 𝓢.survivalTimes x) (hs : s ∈ 𝓢.survivalTimes x) :
    𝓢.survivalPoint (𝓢.survivalPoint x t) s = 𝓢.survivalPoint x s := by
  have hxy := survivesTo_survivalPoint ht
  have hys : s ∈ 𝓢.survivalTimes (𝓢.survivalPoint x t) :=
    hxy.survivalTimes_eq.symm ▸ hs
  exact (hxy.trans (survivesTo_survivalPoint hys)).survivalPoint_eq.symm

end RicciFlow.Geometry.RicciFlowSpacetime

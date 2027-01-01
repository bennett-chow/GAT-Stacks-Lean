/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.OpenParabolic
/-! # Compatibility of guarded parabolic future endpoints
The center-survival argument identifies capped future heights independently of
spatial radius or past window. It supplies the compatibility needed to exhaust
the finite-radius II9.24 outputs in corrected Bamler III Lem_tdrrm(g).
All neighborhoods and survival times are those of the actual atlas spacetime.
-/
set_option autoImplicit false
open Set
namespace RicciFlow.Geometry.RicciFlowSpacetime
universe u
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  {𝓢 : RicciFlowSpacetime I 𝓜}

/-- A positive open parabolic neighborhood contains its center. -/
theorem mem_openParabolicNbhd_self {x : 𝓜} {D Tm Tp : ℝ}
    (hD : 0 < D) (hm : 0 < Tm) (hp : 0 < Tp) :
    x ∈ 𝓢.openParabolicNbhd x D Tm Tp := by
  exact ⟨𝓢.mem_parabolicNbhd.2 ⟨x, 𝓢.mem_sliceBall_self hD, 𝓢.time x,
    ⟨by linarith, by linarith⟩, 𝓢.survivesTo_self x⟩, by linarith, by linarith⟩

/-- An unscathed future cannot extend past an admitted time at which its center dies. -/
theorem IsOpenUnscathed.future_le_of_not_survives {x : 𝓜} {D Tm Tp q : ℝ}
    (h : 𝓢.IsOpenUnscathed x D Tm Tp) (hD : 0 < D) (hm : 0 < Tm)
    (hq : 0 < q) (hi : 𝓢.time x + q ∈ I)
    (hd : 𝓢.time x + q ∉ 𝓢.survivalTimes x) : Tp ≤ q := by
  apply le_of_not_gt
  intro hlt
  exact hd (h.2 x (𝓢.mem_sliceBall_self hD) ⟨⟨by linarith, by linarith⟩, hi⟩)

/-- Capping a future window at an excluded upper time changes no actual point. -/
theorem openParabolicNbhd_min_future_of_time_lt (𝓢 : RicciFlowSpacetime I 𝓜)
    {T : ℝ} (hI : I ⊆ Iio T) (x : 𝓜) (D Tm Tp : ℝ) :
    𝓢.openParabolicNbhd x D Tm (min Tp (T - 𝓢.time x)) =
      𝓢.openParabolicNbhd x D Tm Tp := by
  apply Subset.antisymm (𝓢.openParabolicNbhd_mono_right x (min_le_left _ _))
  intro z hz
  obtain ⟨y, hy, t, ht, hyt⟩ := 𝓢.mem_parabolicNbhd.1 hz.1
  have hzT : 𝓢.time z < T := hI (𝓢.time_mem z)
  have htp : 𝓢.time z < 𝓢.time x + min Tp (T - 𝓢.time x) := by
    rw [add_min]
    exact lt_min hz.2.2 (by linarith)
  exact ⟨𝓢.mem_parabolicNbhd.2 ⟨y, hy, t,
    ⟨ht.1, by linarith [hyt.time_eq]⟩, hyt⟩, hz.2.1, htp⟩

/-- Guarded fatal endpoints force the exact compatibility of capped future heights.
The future budgets are ordered; the two spatial radii and past windows need not be. -/
theorem capped_future_eq_min_of_guarded_center_death
    {x : 𝓜} {D₁ D₂ Tm₁ Tm₂ a b A B T : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hm₁ : 0 < Tm₁) (hm₂ : 0 < Tm₂)
    (ha : a ∈ Ioc 0 A) (hb : b ∈ Ioc 0 B) (hAB : A ≤ B)
    (hadmit : Ioo (𝓢.time x) T ⊆ I)
    (hu₁ : 𝓢.IsOpenUnscathed x D₁ Tm₁ a)
    (hu₂ : 𝓢.IsOpenUnscathed x D₂ Tm₂ b)
    (hd₁ : a < A → 𝓢.time x + a < T → 𝓢.time x + a ∉ 𝓢.survivalTimes x)
    (hd₂ : b < B → 𝓢.time x + b < T → 𝓢.time x + b ∉ 𝓢.survivalTimes x) :
    min a (T - 𝓢.time x) = min A (min b (T - 𝓢.time x)) := by
  have hab : min a (T - 𝓢.time x) ≤ min b (T - 𝓢.time x) := by
    apply le_of_not_gt
    intro hlt
    have hb_lt : b < min a (T - 𝓢.time x) := by
      rcases min_lt_iff.mp hlt with h | h
      · exact h
      · exact (not_lt_of_ge (min_le_right _ _) h).elim
    have hbA : b < A := (hb_lt.trans_le (min_le_left _ _)).trans_le ha.2
    have hbT : 𝓢.time x + b < T := by linarith [hb_lt.trans_le (min_le_right _ _)]
    have hle := hu₁.future_le_of_not_survives hD₁ hm₁ hb.1
      (hadmit ⟨by linarith [hb.1], hbT⟩) (hd₂ (hbA.trans_le hAB) hbT)
    exact (not_lt_of_ge hle) (hb_lt.trans_le (min_le_left _ _))
  refine le_antisymm (le_min ((min_le_left _ _).trans ha.2) hab) ?_
  apply le_of_not_gt
  intro hlt
  have ha_lt : a < min A (min b (T - 𝓢.time x)) := by
    rcases min_lt_iff.mp hlt with h | h
    · exact h
    · exact (not_lt_of_ge ((min_le_right _ _).trans (min_le_right _ _)) h).elim
  have haA : a < A := ha_lt.trans_le (min_le_left _ _)
  have hab' : a < b := (ha_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have haT : 𝓢.time x + a < T := by
    linarith [(ha_lt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)]
  have hle := hu₂.future_le_of_not_survives hD₂ hm₂ ha.1
    (hadmit ⟨by linarith [ha.1], haT⟩) (hd₁ haA haT)
  exact (not_lt_of_ge hle) hab'

end RicciFlow.Geometry.RicciFlowSpacetime

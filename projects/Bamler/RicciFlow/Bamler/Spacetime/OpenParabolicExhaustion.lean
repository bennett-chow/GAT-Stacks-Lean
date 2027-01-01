/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.OpenParabolic

/-!
# Exhausting open parabolic neighborhoods by closed time windows

The definition preceding Bamler II, arXiv:2008.09298v2,
`Thm_conv_parab_nbhd`, requires compactness of every strictly smaller spatial ball.
Consequently its following open/closed equivalence must shrink the spatial radius
as well as both time bounds. These results state that corrected exhaustion for
the actual atlas spacetime, its slice distance and its worldlines. This is a
dependency for Bamler III `Lem_tdrrm_g`, whose neighborhood is ordinary parabolic.

All parameters are real; nonpositive radii give empty balls. The time windows
are intersected with actual survival times, so no existence is asserted at a
missing time or at an open endpoint.
-/

open Set
open scoped ENNReal

namespace RicciFlow.Geometry.RicciFlowSpacetime

universe u
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  {𝓢 : RicciFlowSpacetime I 𝓜}

private theorem exists_lt_mem_sliceBall {x y : 𝓜} {D : ℝ}
    (hy : y ∈ 𝓢.sliceBall x D) : ∃ A < D, y ∈ 𝓢.sliceBall x A := by
  obtain ⟨A, hA, hAD⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal hy.2)
  exact ⟨A, hAD, hy.1, (ENNReal.lt_ofReal_iff_toReal_lt hy.2.ne_top).2 hA⟩

/-- An open parabolic neighborhood is exhausted by ordinary parabolic neighborhoods
with strictly smaller spatial radius and strictly smaller past and future bounds. -/
theorem openParabolicNbhd_eq_iUnion (𝓢 : RicciFlowSpacetime I 𝓜) (x : 𝓜)
    (D Tm Tp : ℝ) :
    𝓢.openParabolicNbhd x D Tm Tp =
      ⋃ A < D, ⋃ Tm' < Tm, ⋃ Tp' < Tp, 𝓢.parabolicNbhd x A Tm' Tp' := by
  ext z
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hz, hztime⟩
    obtain ⟨y, hy, t, -, hyz⟩ := 𝓢.mem_parabolicNbhd.1 hz
    obtain ⟨A, hAD, hyA⟩ := exists_lt_mem_sliceBall hy
    refine ⟨A, hAD, 𝓢.time x - 𝓢.time z, by linarith [hztime.1],
      𝓢.time z - 𝓢.time x, by linarith [hztime.2], ?_⟩
    exact 𝓢.mem_parabolicNbhd.2 ⟨y, hyA, t,
      ⟨by linarith [hyz.time_eq], by linarith [hyz.time_eq]⟩, hyz⟩
  · rintro ⟨A, hAD, Tm', hm, Tp', hp, hz⟩
    obtain ⟨y, hy, t, ht, hyz⟩ := 𝓢.mem_parabolicNbhd.1 hz
    exact ⟨𝓢.mem_parabolicNbhd.2 ⟨y, 𝓢.sliceBall_mono x hAD.le hy, t,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, hyz⟩,
      ⟨by linarith [ht.1, hyz.time_eq], by linarith [ht.2, hyz.time_eq]⟩⟩

/-- The corrected open/closed unscathedness equivalence: shrink the spatial
radius and both time bounds. Compactness at the full spatial radius is not required. -/
theorem isOpenUnscathed_iff_forall_lt (𝓢 : RicciFlowSpacetime I 𝓜) (x : 𝓜)
    (D Tm Tp : ℝ) :
    𝓢.IsOpenUnscathed x D Tm Tp ↔
      ∀ A < D, ∀ Tm' < Tm, ∀ Tp' < Tp, 𝓢.IsUnscathed x A Tm' Tp' := by
  constructor
  · exact fun h _ hA _ hm _ hp => h.isUnscathed hA hm hp
  · intro h
    refine ⟨fun A hA => (h A hA (Tm - 1) (by linarith)
      (Tp - 1) (by linarith)).1, ?_⟩
    intro y hy t ht
    obtain ⟨A, hAD, hyA⟩ := exists_lt_mem_sliceBall hy
    exact (h A hAD (𝓢.time x - t) (by linarith [ht.1.1])
      (t - 𝓢.time x) (by linarith [ht.1.2])).2 y hyA
      ⟨⟨by linarith, by linarith⟩, ht.2⟩

end RicciFlow.Geometry.RicciFlowSpacetime

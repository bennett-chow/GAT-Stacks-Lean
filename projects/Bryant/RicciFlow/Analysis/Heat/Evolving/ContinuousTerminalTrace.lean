/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Joint continuity at an terminal face from a uniform continuous error -/
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Heat.Evolving

/-- Joint earlier-time continuity and a spatially uniform error tending to
zero extend an actual evolution continuously to its prescribed terminal data. -/
theorem continuousOn_closed_of_terminal_error
    {X : Type*} [TopologicalSpace X] {a T : ℝ}
    (U : ℝ → X → ℝ) (f : X → ℝ) (hf : Continuous f)
    (hterminal : ∀ x, U T x = f x)
    (hbefore : ContinuousOn (Function.uncurry U) (Ico a T ×ˢ univ))
    (e : ℝ → ℝ) (he : ContinuousAt e T) (he0 : e T = 0)
    (herror : ∀ t ∈ Icc a T, ∀ x, |U t x - f x| ≤ e t) :
    ContinuousOn (Function.uncurry U) (Icc a T ×ˢ univ) := by
  rintro ⟨t, x⟩ hp
  by_cases ht : t = T
  · subst t
    have hgap : Tendsto (fun q : ℝ × X => e q.1)
        (𝓝[Icc a T ×ˢ univ] (T, x)) (𝓝 0) := by
      rw [← he0]
      exact (he.comp continuousAt_fst).continuousWithinAt
    have hdiff : Tendsto (fun q : ℝ × X => U q.1 q.2 - f q.2)
        (𝓝[Icc a T ×ˢ univ] (T, x)) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hgap
      filter_upwards [self_mem_nhdsWithin] with q hq
      simpa only [Real.norm_eq_abs] using herror q.1 hq.1 q.2
    have hf' : Tendsto (fun q : ℝ × X => f q.2)
        (𝓝[Icc a T ×ˢ univ] (T, x)) (𝓝 (f x)) :=
      (hf.comp continuous_snd).continuousWithinAt
    change Tendsto (fun q : ℝ × X => U q.1 q.2) _ (𝓝 (U T x))
    rw [hterminal]
    simpa only [sub_add_cancel, zero_add, Function.uncurry] using hdiff.add hf'
  · have htT : t < T := lt_of_le_of_ne hp.1.2 ht
    apply (hbefore (t, x) ⟨⟨hp.1.1, htT⟩, mem_univ x⟩).mono_of_mem_nhdsWithin
    have hn : {q : ℝ × X | q.1 < T} ∈ 𝓝 (t, x) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds htT
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with q hq hqt
    exact ⟨⟨hq.1.1, hqt⟩, mem_univ _⟩

end RicciFlow.Analysis.Heat.Evolving

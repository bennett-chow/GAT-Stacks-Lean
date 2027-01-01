/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Joint continuity at an initial face from a uniform affine error -/
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Heat.Evolving

/-- Joint positive-time continuity and one spatially uniform initial error
extend the actual evolution continuously to its prescribed initial data. -/
theorem continuousOn_closed_of_affine_initial_error
    {X : Type*} [TopologicalSpace X] {s b D : ℝ}
    (U : ℝ → X → ℝ) (f : X → ℝ) (hf : Continuous f)
    (hinit : ∀ x, U s x = f x)
    (hpos : ContinuousOn (Function.uncurry U) (Ioc s b ×ˢ univ))
    (herror : ∀ t ∈ Icc s b, ∀ x, |U t x - f x| ≤ D * (t - s)) :
    ContinuousOn (Function.uncurry U) (Icc s b ×ˢ univ) := by
  rintro ⟨t, x⟩ hp
  by_cases ht : t = s
  · subst t
    have hgap : Tendsto (fun q : ℝ × X => D * (q.1 - s))
        (𝓝[Icc s b ×ˢ univ] (s, x)) (𝓝 0) := by
      have hc : Continuous (fun q : ℝ × X => D * (q.1 - s)) :=
        continuous_const.mul (continuous_fst.sub continuous_const)
      have hh := hc.continuousWithinAt (s := Icc s b ×ˢ (univ : Set X)) (x := (s, x))
      change Tendsto _ _ (𝓝 (D * (s - s))) at hh
      simpa using hh
    have he : Tendsto (fun q : ℝ × X => U q.1 q.2 - f q.2)
        (𝓝[Icc s b ×ˢ univ] (s, x)) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hgap
      filter_upwards [self_mem_nhdsWithin] with q hq
      simpa only [Real.norm_eq_abs] using herror q.1 hq.1 q.2
    have hf' : Tendsto (fun q : ℝ × X => f q.2)
        (𝓝[Icc s b ×ˢ univ] (s, x)) (𝓝 (f x)) :=
      (hf.comp continuous_snd).continuousWithinAt
    change Tendsto (fun q : ℝ × X => U q.1 q.2) _ (𝓝 (U s x))
    rw [hinit]
    simpa only [sub_add_cancel, zero_add, Function.uncurry] using he.add hf'
  · have hst : s < t := lt_of_le_of_ne hp.1.1 (Ne.symm ht)
    apply (hpos (t, x) ⟨⟨hst, hp.1.2⟩, mem_univ x⟩).mono_of_mem_nhdsWithin
    have hn : {q : ℝ × X | s < q.1} ∈ 𝓝 (t, x) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hst
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with q hq hqt
    exact ⟨⟨hqt, hq.1.2⟩, mem_univ _⟩

end RicciFlow.Analysis.Heat.Evolving

/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform pole limits from one two-time affine modulus -/
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Heat.Evolving

/-- One bound uniform in both times gives both approaches to the diagonal,
uniformly over all spatial parameters. -/
theorem uniform_pole_limits_of_vanishing_modulus {X : Type*} {a b : ℝ}
    (U : ℝ → ℝ → X → ℝ) (f : X → ℝ) (ρ : ℝ → ℝ)
    (hρ : ContinuousAt ρ 0) (hzero : ρ 0 = 0)
    (h : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x, |U s t x - f x| ≤ ρ (t - s)) :
    (∀ s, a ≤ s → s < b → TendstoUniformly (fun t => U s t) f (𝓝[Ioc s b] s)) ∧
    (∀ t, a < t → t ≤ b → TendstoUniformly (fun s => U s t) f (𝓝[Ico a t] t)) := by
  have general {l : Filter ℝ} (V : ℝ → X → ℝ) (r : ℝ → ℝ)
      (hr : Tendsto r l (𝓝 0)) (hv : ∀ᶠ i in l, ∀ x, |V i x - f x| ≤ r i) :
      TendstoUniformly V f l := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hv, hr.eventually (gt_mem_nhds hε)] with i hi hir x
    simpa only [Real.dist_eq, abs_sub_comm] using (hi x).trans_lt hir
  constructor
  · intro s has _
    apply general (fun t => U s t) (fun t => ρ (t - s))
    · have hh : Tendsto (fun t : ℝ => t - s) (𝓝[Ioc s b] s) (𝓝 0) := by
        simpa using (tendsto_id.sub_const s).mono_left
          (nhdsWithin_le_nhds : 𝓝[Ioc s b] s ≤ 𝓝 s)
      simpa only [hzero, Function.comp_def] using hρ.tendsto.comp hh
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact h s t has ht.1 ht.2
  · intro t _ htb
    apply general (fun s => U s t) (fun s => ρ (t - s))
    · have hh : Tendsto (fun s : ℝ => t - s) (𝓝[Ico a t] t) (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := t)).sub tendsto_id).mono_left
          (nhdsWithin_le_nhds : 𝓝[Ico a t] t ≤ 𝓝 t)
      simpa only [hzero, Function.comp_def] using hρ.tendsto.comp hh
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact h s t hs.1 hs.2 htb

end RicciFlow.Analysis.Heat.Evolving

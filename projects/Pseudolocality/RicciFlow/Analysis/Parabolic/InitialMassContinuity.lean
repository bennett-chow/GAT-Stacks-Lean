/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.NhdsSet

/-! # Joint initial continuity from an actual local compact-test barrier -/

open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Parabolic
variable {X : Type*} [TopologicalSpace X]

/-- An upper mass bound one and one actual compact-test lower barrier equal to
one near the base point force joint initial continuity. This is a local squeeze
argument; it does not differentiate a whole-space mass integral. -/
theorem continuousWithinAt_initial_of_test_barrier
    (m : ℝ → X → ℝ) {a b A : ℝ} {x : X} (hab : a ≤ b)
    (h : X → ℝ) (hone : h =ᶠ[𝓝 x] fun _ => 1)
    (hupper : ∀ t ∈ Icc a b, ∀ y, m t y ≤ 1)
    (hlower : ∀ t ∈ Icc a b, ∀ y, h y - A * (t - a) ≤ m t y) :
    m a x = 1 ∧
      ContinuousWithinAt (fun z : ℝ × X => m z.1 z.2) (Icc a b ×ˢ univ) (a, x) := by
  have hstart : m a x = 1 := by
    have hl := hlower a ⟨le_refl a, hab⟩ x
    have hu := hupper a ⟨le_refl a, hab⟩ x
    have hx : h x = 1 := hone.eq_of_nhds
    rw [hx, sub_self, mul_zero, sub_zero] at hl
    exact le_antisymm hu hl
  refine ⟨hstart, ?_⟩
  change Tendsto (fun z : ℝ × X => m z.1 z.2)
    (𝓝[Icc a b ×ˢ univ] (a, x)) (𝓝 (m a x))
  rw [hstart]
  have hone' : ∀ᶠ z in 𝓝[Icc a b ×ˢ univ] (a, x), h z.2 = 1 :=
    (continuous_snd.tendsto (a, x)).mono_left nhdsWithin_le_nhds hone
  have hlow : ∀ᶠ z in 𝓝[Icc a b ×ˢ univ] (a, x),
      1 - A * (z.1 - a) ≤ m z.1 z.2 := by
    filter_upwards [self_mem_nhdsWithin, hone'] with z hz hz1
    simpa only [hz1] using hlower z.1 hz.1 z.2
  have hupp : ∀ᶠ z in 𝓝[Icc a b ×ˢ univ] (a, x), m z.1 z.2 ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hupper z.1 hz.1 z.2
  have hc : Continuous (fun z : ℝ × X => 1 - A * (z.1 - a)) :=
    continuous_const.sub (continuous_const.mul (continuous_fst.sub continuous_const))
  have ht : Tendsto (fun z : ℝ × X => 1 - A * (z.1 - a))
      (𝓝[Icc a b ×ˢ univ] (a, x)) (𝓝 1) := by
    simpa only [sub_self, mul_zero, sub_zero] using
      (hc.tendsto (a, x)).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds hlow hupp
end RicciFlow.Analysis.Parabolic

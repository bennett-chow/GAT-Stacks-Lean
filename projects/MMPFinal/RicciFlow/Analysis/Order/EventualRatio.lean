/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Eventual upper bounds under positive limiting normalization

A convergent positive denominator transfers one-sided eventual numerator
budgets without requiring convergence or positivity of the numerator.
-/

noncomputable section
open Filter
open scoped Topology
namespace Filter
/-- An eventual upper budget divides by a denominator converging to a positive number. -/
theorem eventually_div_le_of_eventual_upper_bound
    {J : Type*} {l : Filter J} {A D : J → ℝ} {a d : ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (hD : Tendsto D l (𝓝 d))
    (hA : ∀ δ > 0, ∀ᶠ i in l, A i ≤ a + δ) :
    ∀ ε > 0, ∀ᶠ i in l, A i / D i ≤ a / d + ε := by
  have hc : ContinuousAt (fun δ : ℝ => (a + δ) / (d - δ)) 0 :=
    (continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by simpa using ne_of_gt hd)
  have ht : Tendsto (fun δ : ℝ => (a + δ) / (d - δ))
      (𝓝[Set.Ioi 0] 0) (𝓝 (a / d)) := by
    simpa only [add_zero, sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  intro ε hε
  have hgood : ∀ᶠ δ in 𝓝[Set.Ioi 0] (0 : ℝ),
      0 < δ ∧ δ < d ∧ (a + δ) / (d - δ) < a / d + ε := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds,
      ht.eventually_lt_const (lt_add_of_pos_right _ hε)] with δ hδ hδd hδb
    exact ⟨hδ, hδd, hδb⟩
  obtain ⟨δ, hδ, hδd, hδb⟩ := hgood.exists
  filter_upwards [hA δ hδ, hD.eventually_const_lt (sub_lt_self d hδ)] with i hAi hDi
  have hden : 0 < d - δ := sub_pos.mpr hδd
  have hDpos : 0 < D i := hden.trans hDi
  have h1 := div_le_div_of_nonneg_right hAi hDpos.le
  have h2 := div_le_div_of_nonneg_left (add_nonneg ha hδ.le) hden hDi.le
  exact (h1.trans h2).trans hδb.le
end Filter


/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Compact

/-! # Uniform positive lower bounds near a positive compact limit -/
set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RicciFlow.Analysis.Calculus.Compactness
variable {X ι : Type*} [TopologicalSpace X]

/-- A continuous positive function on a compact set has a strictly positive
uniform lower bound, also when the compact set is empty. -/
theorem exists_positive_lower_bound_on_compact {K : Set X} (hK : IsCompact K)
    {g : X → ℝ} (hg : ContinuousOn g K) (hpos : ∀ x ∈ K, 0 < g x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ g x := by
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨1, zero_lt_one, ?_⟩
    simp [h]
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h hg
    exact ⟨g x, hpos x hx, hmin⟩

/-- Uniform convergence to a positive continuous compact limit gives one
positive lower bound for both the limit and every sufficiently late input. -/
theorem exists_eventual_positive_lower_bound_of_uniform_limit
    {K : Set X} (hK : IsCompact K) {f : ι → X → ℝ} {g : X → ℝ} {l : Filter ι}
    (hg : ContinuousOn g K) (hpos : ∀ x ∈ K, 0 < g x)
    (hconv : TendstoUniformlyOn f g l K) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ K, δ ≤ g x) ∧
      ∀ᶠ n in l, ∀ x ∈ K, δ ≤ f n x := by
  obtain ⟨δ, hδ, hbound⟩ := exists_positive_lower_bound_on_compact hK hg hpos
  refine ⟨δ / 2, by positivity, (fun x hx => (by linarith [hbound x hx])), ?_⟩
  filter_upwards [tendstoUniformlyOn_iff.mp hconv (δ / 2) (by positivity)] with n hn
  intro x hx
  have hdist := hn x hx
  rw [Real.dist_eq] at hdist
  have hsmall := (abs_lt.mp hdist).2
  linarith [hbound x hx]

end RicciFlow.Analysis.Calculus.Compactness

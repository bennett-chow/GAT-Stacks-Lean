/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic

/-! Compare zero extensions using only the cross-distances between two sets of parameters. -/
open Function Set Filter
open scoped Topology
namespace Metric

/-- If both zero extensions carry the same values on the support parameters, convergence
of all cross-distances and a uniform source Lipschitz bound give uniform convergence on
the observation parameters. Neither parameterization needs to cover the other patch. -/
theorem tendstoUniformly_of_common_support_parameters
    {Z T Y : Type*} [PseudoMetricSpace Y] {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)]
    (φ : ∀ i, Z → X i) (ψ : ∀ i, T → X i) (P : Z → Y) (Q : T → Y)
    (u : Z → ℝ) (f : ∀ i, X i → ℝ) (F : Y → ℝ)
    (hf : ∀ i z, f i (φ i z) = u z) (hF : ∀ z, F (P z) = u z)
    (hs : ∀ i, support (f i) ⊆ range (φ i)) (hS : support F ⊆ range P)
    (hcont : UniformContinuousOn F (range P ∪ range Q))
    {C : ℝ} (hC : 0 ≤ C) (hLip : ∀ i t z,
      dist (f i (ψ i t)) (f i (φ i z)) ≤ C * dist (ψ i t) (φ i z))
    (hd : ∀ η > 0, ∀ᶠ i in atTop, ∀ t z,
      |dist (ψ i t) (φ i z) - dist (Q t) (P z)| < η) :
    TendstoUniformly (fun i => f i ∘ ψ i) (F ∘ Q) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨η, hη, hnear⟩ := Metric.uniformContinuousOn_iff.mp hcont ε hε
  have hp : 0 < C + 1 := by positivity
  filter_upwards [hd η hη, hd (ε / (C + 1)) (div_pos hε hp)] with i hi hCi
  intro t
  change dist (F (Q t)) (f i (ψ i t)) < ε
  by_cases hy : f i (ψ i t) ≠ 0
  · obtain ⟨z, hz⟩ := hs i hy
    have hc := hi t z
    rw [hz, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at hc
    rw [← hz, hf, ← hF]
    exact hnear _ (Or.inr (mem_range_self t)) _ (Or.inl (mem_range_self z)) hc
  by_cases hy' : F (Q t) ≠ 0
  · obtain ⟨z, hz⟩ := hS hy'
    have hc := hCi t z
    rw [hz, dist_self, sub_zero, abs_of_nonneg dist_nonneg] at hc
    rw [← hz, hF, ← hf i, dist_comm]
    have hb := (lt_div_iff₀ hp).mp hc
    exact (hLip i t z).trans_lt (by nlinarith [dist_nonneg (x := ψ i t) (y := φ i z)])
  simpa [not_ne_iff.mp hy, not_ne_iff.mp hy'] using hε

end Metric

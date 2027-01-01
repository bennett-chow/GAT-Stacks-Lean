/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! # Continuous induction for actual worldline distance functions

Local forward nonexpansion alone does not rule out jumps. The continuity input
is retained here; the geometric compact-ball comparison supplies it separately.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Continuous local forward nonexpansion propagates across a closed interval. -/
theorem worldline_distance_le_of_local_nonincrease {D : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn D (Icc a b))
    (hlocal : ∀ r ∈ Ico a b, ∀ᶠ u in 𝓝[>] r, D u ≤ D r) : D b ≤ D a := by
  let P := {r | D r ≤ D a}
  have hclosed : IsClosed (P ∩ Icc a b) := by
    dsimp only [P]
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub := hclosed.Icc_subset_of_forall_mem_nhdsWithin
    (show D a ≤ D a from le_rfl) (by
      rintro r ⟨hrP, hr⟩
      filter_upwards [hlocal r hr] with u hu
      exact hu.trans hrP)
  exact hsub (right_mem_Icc.mpr hab)

/-- Arbitrarily sharp two-sided multiplicative comparison proves continuity of
a finite nonnegative distance. This includes shortcuts outside a flow chart once
first-exit compact-ball comparison has been established. -/
theorem worldline_distance_tendsto_of_multiplicative_comparison
    {α : Type*} {l : Filter α} {D : α → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hD : ∀ᶠ t in l, 0 ≤ D t)
    (hcomp : ∀ C : ℝ, 1 < C → ∀ᶠ t in l, D t ≤ C * d ∧ d ≤ C * D t) :
    Tendsto D l (𝓝 d) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := 1 + ε / (2 * (d + 1))
  have hden : 0 < 2 * (d + 1) := by linarith
  have hC : 1 < C := by dsimp [C]; linarith [div_pos hε hden]
  have hsmall : (C - 1) * d < ε := by
    have hq : 0 < ε / (2 * (d + 1)) := div_pos hε hden
    have heq : (ε / (2 * (d + 1))) * (2 * (d + 1)) = ε :=
      div_mul_cancel₀ ε hden.ne'
    dsimp [C]
    nlinarith
  filter_upwards [hD, hcomp C hC] with t ht htc
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hlin : (C - 1) * (d - ε) < ε := by
      have hpos : 0 < C - 1 := sub_pos.mpr hC
      nlinarith
    nlinarith [htc.2]
  · nlinarith [htc.1]

end RicciFlow.VolumeDichotomy

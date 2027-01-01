/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar equation.
-/
import ScalarMass
import Mathlib.Tactic.Linarith

/-! # Using the trace to dominate the sum of positive factors

For the complex eigenvalues the pointwise inequality is equality.
For equal factors from the real Gram determinant it is AM–GM.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {K L : Set E}
    {ι : Type*} [Fintype ι]

theorem scalar_trace_mass_le (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) {a : E → ℝ} (ha : ContinuousOn a L)
    {tr : ℝ → E → ℝ} {w : ℝ → ι → E → ℝ}
    (ht : ∀ᶠ t in 𝓝[>] 0, ContinuousOn (tr t) L ∧
      (∀ i, ContinuousOn (w t i) L) ∧
      ∀ x ∈ L, 0 ≤ tr t x ∧ 4 * tr t x ≤ a x + ∑ i, w t i x)
    (hw : ∀ η : E → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ interior L →
      ∃ d : ι → ℝ, ∀ i, Tendsto (fun t => ∫ x in L, w t i x * η x ∂μ)
        (𝓝[>] 0) (𝓝 (d i))) :
    ∃ (W : ℝ → ℝ) (r : ℝ),
      (∀ᶠ t in 𝓝[>] 0, (∫ x in K, tr t x ∂μ) ≤ W t) ∧
      Tendsto W (𝓝[>] 0) (𝓝 r) := by
  let H := fun t x => (a x + ∑ i, w t i x) / 4
  have hH (t : ℝ) (hc : ∀ i, ContinuousOn (w t i) L) : ContinuousOn (H t) L :=
    (ha.add (continuousOn_finsetSum Finset.univ (fun i _ => hc i))).div_const 4
  have hh : ∀ᶠ t in 𝓝[>] 0, ContinuousOn (H t) L ∧
      (∀ i, ContinuousOn (w t i) L) ∧
      ∀ x ∈ L, 0 ≤ H t x ∧ 4 * H t x = a x + ∑ i, w t i x := by
    filter_upwards [ht] with t h
    refine ⟨hH t h.2.1, h.2.1, fun x hx => ?_⟩
    obtain ⟨hp, hle⟩ := h.2.2 x hx
    unfold H
    constructor <;> linarith
  obtain ⟨W, r, hW, hr⟩ := scalar_trace_mass hK hL hKL ha hh hw
  refine ⟨W, r, ?_, hr⟩
  filter_upwards [ht, hW] with t h hW'
  have hKL' := hKL.trans interior_subset
  refine le_trans ?_ hW'
  refine setIntegral_mono_on ((h.1.mono hKL').integrableOn_compact hK)
    (((hH t h.2.1).mono hKL').integrableOn_compact hK) hK.measurableSet ?_
  intro x hx
  unfold H
  linarith only [(h.2.2 x (hKL' hx)).2]

end MMPCheck

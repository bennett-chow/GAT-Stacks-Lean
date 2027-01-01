/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Equicontinuity from eventual extended-radius error bounds
The canonical compact uniformity preserves the original ENNReal topology, including
infinity. Compactness converts two additive order bounds into uniform closeness;
individual continuity handles finitely many functions preceding each local tail.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace ENNReal
private theorem exists_add_error_subset {U : Set (ℝ≥0∞ × ℝ≥0∞)}
    (hU : U ∈ 𝓝ˢ (diagonal ℝ≥0∞)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b : ℝ≥0∞,
      a ≤ b + ENNReal.ofReal ε → b ≤ a + ENNReal.ofReal ε → (a, b) ∈ U := by
  by_contra! hn
  choose a b hab hba hbad using fun n : ℕ =>
    hn (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, _, κ, hκ, hz⟩ := isCompact_univ.tendsto_subseq
    (fun n => mem_univ (a n, b n))
  have ha := (continuous_fst.tendsto z).comp hz
  have hb := (continuous_snd.tendsto z).comp hz
  have he : Tendsto (fun k => ENNReal.ofReal (1 / ((κ k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ.tendsto_atTop)
  have h1 : z.1 ≤ z.2 := by
    simpa only [add_zero] using le_of_tendsto_of_tendsto ha (hb.add he)
      (Eventually.of_forall fun k => hab (κ k))
  have h2 : z.2 ≤ z.1 := by
    simpa only [add_zero] using le_of_tendsto_of_tendsto hb (ha.add he)
      (Eventually.of_forall fun k => hba (κ k))
  have hmem : U ∈ 𝓝 z := mem_nhdsSet_iff_forall.mp hU z (le_antisymm h1 h2)
  obtain ⟨k, hk⟩ := (hz.eventually hmem).exists
  exact hbad (κ k) hk

/-- Continuous ENNReal-valued functions with a vanishing local additive modulus for
each sufficiently late tail are equicontinuous in the canonical compact uniformity.
No bound on the function values or exclusion of infinity is required. -/
theorem equicontinuous_of_eventual_add_modulus
    {X : Type*} [TopologicalSpace X] (F : ℕ → X → ℝ≥0∞)
    (hc : ∀ n, Continuous (F n))
    (hm : ∀ x, ∃ N : ℕ, ∃ e : X → ℝ≥0∞, Tendsto e (𝓝 x) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 x, ∀ n, N ≤ n → F n x ≤ F n y + e y ∧ F n y ≤ F n x + e y) :
    let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
    Equicontinuous F := by
  let : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
  change Equicontinuous F
  intro x U hU
  obtain ⟨ε, hε, hsub⟩ := exists_add_error_subset hU
  obtain ⟨N, e, he, hb⟩ := hm x
  have hsmall : ∀ᶠ y in 𝓝 x, e y < ENNReal.ofReal ε :=
    he.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hε))
  have hhead : ∀ᶠ y in 𝓝 x, ∀ j : Fin N, (F j x, F j y) ∈ U := by
    apply eventually_all.mpr
    intro j
    exact (hc j).tendsto x (UniformSpace.ball_mem_nhds _ hU)
  filter_upwards [hb, hsmall, hhead] with y hy hsmall hhead n
  by_cases hn : N ≤ n
  · exact hsub (F n x) (F n y)
      ((hy n hn).1.trans (add_le_add le_rfl hsmall.le))
      ((hy n hn).2.trans (add_le_add le_rfl hsmall.le))
  · exact hhead ⟨n, Nat.lt_of_not_ge hn⟩
end ENNReal

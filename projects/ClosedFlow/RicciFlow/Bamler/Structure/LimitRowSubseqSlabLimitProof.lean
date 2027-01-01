/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren
import RicciFlow.Bamler.MetricFlow.PairFutureContinuousVaryingFull
import RicciFlow.VolumeDichotomy.AncientPoleLimit

/-! # Subsequential `𝔽`-limits of limit rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(lines 7101–7106); Bamler II, Corollary 7.5 and Theorem 7.6.

* `limitRowSubseqSlabLimit`: `LimitRowSubseqSlabLimitStatement E`. Along any subsequence `ψ`
  of a limit-row family with tolerances tending to zero, the translated slab pairs
  `(Z (ψ n)).slabPair` over `[-tolerance⁻¹, 0]` are fully defined, `H_n`-concentrated pairs in
  `F_{I_n}(H_n, 0, 1, 1)` whose slab starts tend to `-∞`. The corrected varying-interval
  Theorem 7.6 (`exists_futureContinuous_limit_of_varying_intervals`) gives a further
  subsequence `κ`, a future-continuous limit pair over `(-∞, 0]` and one complete separable
  correspondence with convergence on compact time intervals; the pole slice of the limit is a
  single point by `hasSingletonSlice_of_terminal_zero_variance`. This is the proof of
  `exists_kernelSlabPair_limit` run directly on the limit-row slab pairs, so no transport is
  needed: the resulting family is `limitRowFamily Z (ψ ∘ κ) R` by definition.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 2 of the past flat-limit adapter: subsequential `𝔽`-limits of limit rows.** -/
theorem limitRowSubseqSlabLimit : LimitRowSubseqSlabLimitStatement.{u} E := by
  intro _ Y Z hlim ψ hψ
  let I : ℕ → Set ℝ := fun n => Icc (Z (ψ n)).shiftStart 0
  have hstart : Tendsto (fun n => (Z (ψ n)).shiftStart) atTop atBot :=
    LimitRow.shiftStart_tendsto_atBot (fun n => Z (ψ n)) (hlim.comp hψ.tendsto_atTop)
  have hsup : sSup (Iic (0 : ℝ)) = 0 := csSup_Iic
  have hmem (t : ℝ) : t ∈ Iic (0 : ℝ) ↔ ∀ᶠ n in atTop, t ∈ I n := by
    constructor
    · intro ht
      filter_upwards [hstart.eventually (eventually_le_atBot t)] with n hn
      exact ⟨hn, ht⟩
    · intro ht
      obtain ⟨n, hn⟩ := ht.exists
      exact hn.2
  have hIsup (n : ℕ) : I n ⊆ Iic (sSup (Iic (0 : ℝ))) := by
    rw [hsup]
    intro t ht
    exact ht.2
  have hJ (n : ℕ) : Iic (0 : ℝ) ∩ {sSup (Iic (0 : ℝ))} ⊆ I n := by
    rintro t ⟨-, rfl⟩
    rw [hsup]
    exact ⟨(Z (ψ n)).shiftStart_lt.le, le_rfl⟩
  obtain ⟨κ, hκ, -, -, -, R, hR, hfc, hRb, -, -, C, hCc, hCs, -, hconv, -⟩ :=
    exists_futureContinuous_limit_of_varying_intervals (I := I) (Iinf := Iic (0 : ℝ))
      (H := bamlerHn (Module.finrank ℝ E)) (V := 0) (b := fun _ => 1) (r := 1)
      (fun _ => ordConnected_Icc) ordConnected_Iic bddAbove_Iic hIsup hmem zero_lt_one
      (fun _ _ => zero_lt_one) (fun n => (Z (ψ n)).slabPair)
      (fun n => (Z (ψ n)).slabPair_isFullyDefinedOn)
      (fun n => (Z (ψ n)).slabPair_compactnessBounds (hJ n) zero_le_one (fun _ _ => le_rfl))
  have hT : sSup (Iic (0 : ℝ)) ∈ Iic (0 : ℝ) := by
    rw [hsup]
    exact mem_Iic.mpr le_rfl
  have hp := RicciFlow.VolumeDichotomy.hasSingletonSlice_of_terminal_zero_variance R hT
    (hRb _ Subset.rfl)
  rw [hsup] at hp
  exact ⟨κ, hκ, R, C, hψ.comp hκ, hR, hfc, hRb, hp, hCc, hCs, hconv⟩

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitReachBoundProof
import RicciFlow.Bamler.Structure.LimitToRowKernelWasserstein

/-! # The limit-row `W₁` transfer, and the closed reach bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7129 (`Lem_conv_P_star`); Bamler II, arXiv:2008.09298v2, Definition 6.10.

`centredLimitRowKernelTransfer` proves the frozen `CentredLimitRowKernelTransferStatement`
(`CentredLimitSplitReachBoundProof.lean`) from the generic, proved
`limitToRowKernelWasserstein_le` applied to `C.reindex (Option.map κ)`, the correspondence in
which `CentredLimitPointsConverge` is stated. Both limits have time `s`
(`centredLimitPointsConverge_time_eq_rb`); the limit times `s₀ = (2u + s)/3 < r = (u + 2s)/3`
lie in `R.times = Iic 0`, the limit bound at `r` is the hypothesis, and the slab points over
`x n`, `x' n` at time `s` are the witnesses of the convergences.

`centredLimitSplitReachBound` and `centredLimitSplitDenseReach` are the closed corollaries.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`CentredLimitRowKernelTransferStatement`**, from the generic limit-to-row transfer
`limitToRowKernelWasserstein_le` along `C.reindex (Option.map κ)`. -/
theorem centredLimitRowKernelTransfer : CentredLimitRowKernelTransferStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ s u x x' q q' hx hx' d hd hus ε hε
  have hqt := centredLimitPointsConverge_time_eq_rb hx
  have hqt' := centredLimitPointsConverge_time_eq_rb hx'
  obtain ⟨xs, hxs, hxc⟩ := hx
  obtain ⟨xs', hxs', hxc'⟩ := hx'
  have hsR : s ∈ R.times := hqt ▸ q.time.2
  have hs0 : s ≤ 0 := by
    rw [hlim.2.1] at hsR
    exact hsR
  have hmem : ∀ t : ℝ, t ≤ s → t ∈ R.times := fun t ht => by
    rw [hlim.2.1]
    exact mem_Iic.2 (ht.trans hs0)
  have hord : (limitRowFamily (h.limitRow Y hent) φ R (none.map κ)).times.OrdConnected := by
    rw [show (limitRowFamily (h.limitRow Y hent) φ R (none.map κ)).times = Iic 0 from
      hlim.2.1]
    exact ordConnected_Iic
  let s₀ : R.times := ⟨(2 * u + s) / 3, hmem _ (by linarith)⟩
  let r : R.times := ⟨(u + 2 * s) / 3, hmem _ (by linarith)⟩
  have hra : r < q.time := by
    change (u + 2 * s) / 3 < (q.time : ℝ)
    rw [hqt]
    linarith
  have hrb : r < q'.time := by
    change (u + 2 * s) / 3 < (q'.time : ℝ)
    rw [hqt']
    linarith
  have hsr : s₀ < r := by
    change (2 * u + s) / 3 < (u + 2 * s) / 3
    linarith
  have hev := limitToRowKernelWasserstein_le.{u, u} (C.reindex (Option.map κ))
    (fun t => hlim.2.2.2.2.2.1 t) (fun t => hlim.2.2.2.2.2.2.1 t) hord R.subset q q' xs xs'
    hxc hxc' s₀ r hra hrb hsr d ε hε (hd r hra hrb)
  filter_upwards [hev] with n hn
  intro a a' hat hap hat' hap' v h₁ h₂ hvu
  have key : ∀ b b' : (h.limitRow Y hent (φ (κ n))).slabPair.flow.SpaceTime,
      (b.time : ℝ) = b'.time → Subtype.val b.point = Subtype.val b'.point → b = b' := by
    rintro ⟨tb, pb⟩ ⟨tb', pb'⟩ ht hp
    obtain rfl : tb = tb' := Subtype.ext ht
    obtain rfl : pb = pb' := Subtype.ext hp
    rfl
  obtain rfl : a = xs n := key _ _ (hat.trans (hxs n).1.symm) (hap.trans (hxs n).2.symm)
  obtain rfl : a' = xs' n := key _ _ (hat'.trans (hxs' n).1.symm) (hap'.trans (hxs' n).2.symm)
  refine hn v ?_ h₁ h₂
  change (v : ℝ) ≤ (2 * u + s) / 3
  rw [hvu]
  linarith

variable (E) in
/-- **`CentredLimitSplitReachBoundStatement`, closed.** -/
theorem centredLimitSplitReachBound : CentredLimitSplitReachBoundStatement.{u} E :=
  centredLimitSplitReachBound_of_transfer (centredLimitRowKernelTransfer E)

variable (E) in
/-- **`CentredLimitSplitDenseReachStatement`, closed.** -/
theorem centredLimitSplitDenseReach : CentredLimitSplitDenseReachStatement.{u} E :=
  centredLimitSplitDenseReach_of_bound (centredLimitSplitReachBound E)

end RicciFlow.Bamler.Structure

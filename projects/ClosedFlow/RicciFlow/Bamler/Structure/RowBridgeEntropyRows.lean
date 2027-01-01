/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowBridge
import RicciFlow.Bamler.Structure.Box27NashProofFloor

/-! # The entropy bound at scale `1` for the row bridge, at row level (child (e))

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, §19 (the row bridge, `T_∞ = ∞`):
`rowBridgeEntropy_of_rows` proves the frozen `RowBridgeEntropyStatement` unconditionally.

The proof is the row-level floor `NoncollapsedRFLimit.eventually_final_nashFloor`
(`Box27NashProofFloor.lean`) at the scale `τ = 1`. That floor uses only row-level facts:

* the noncollapsing (2.13) (`L.noncollapsed`) at a pole `(y_k, t_k)` near `μ_{k,t_k}`
  (`box210RowPole`, Bamler III l.661–665);
* `Lem_conv_P_star` at the final point (`eventually_final_wasserstein_lt`): from
  `L.ConvergesToFinal` and the convergence of the `μ_k` within `L.C`, eventually
  `d_{W_1}(μ_{k,s}, ν_{x'_k;s}) < 3` at a fixed past time `s`;
* `Prop_NN_variation_bound` (Bamler I, Thm 5.9 / Cor 5.11, through
  `pointedNashEntropy_ge_of_original_parabolicNeighborhood`) and the two-scale bound
  (Bamler I, Prop 5.2) with `R ≥ -n/(2c)` from the past room.

It does not use `Thm214Nash`, `RowBridgeNashGapStatement`, or any limit-level Nash statement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open RicciFlow.Bamler.Entropy

namespace RicciFlow.Bamler.Structure

/-- **(e) The entropy bound at scale `1`, at row level** (Bamler III §19 row bridge,
`T_∞ = ∞`): the final-point row floor `eventually_final_nashFloor` at `τ = 1`, using
`-1 ∈ (-∞, 0)`. -/
theorem rowBridgeEntropy_of_rows {n : ℕ} [NeZero n] : RowBridgeEntropyStatement n := by
  intro Y₀ τ₀ L t' x' hconv
  exact L.eventually_final_nashFloor hconv one_pos
    (L.fullyDefined ⟨by norm_num, ENNReal.ofReal_lt_top⟩)

end RicciFlow.Bamler.Structure

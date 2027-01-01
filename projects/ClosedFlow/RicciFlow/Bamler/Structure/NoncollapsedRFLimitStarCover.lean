/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210NullEvery
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # The cover of `𝒮*` of the original sequence, closed over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. `NoncollapsedRFLimitStarCoverStatement`
(`Box210NullEvery.lean`) is closed here over

* `NoncollapsedRFLimitSubseqStarCoverStatement`: Theorem 15.28(a)
  (`Thm_SS_dimension_bound_limit`, l.4988–4995, proof l.5016) along SOME subsequence `κ` that
  allows `r̃_Rm` (`Lem_tdrrm`, l.4741), in the `SetSliceCoverAt` form at `Δ = 3`;
* `NoncollapsedRFLimitSubseqSmoothSubsetStatement`: `ℛ*(κ) ⊆ ℛ*` for EVERY strictly increasing
  `κ`.

With `smoothSet_subset_comp_strictMono` (`ℛ* ⊆ ℛ*(κ)`) the second child gives
`𝒮*(κ) = 𝒮*`, so the cover of the first child is a cover of `𝒮*` with the same centres.

## Non-circularity

Neither child mentions `Box210NullEveryStatement`, box #6 or `𝒮* = 𝒮`. The first child is
along a subsequence `κ` (the `r̃` route of Lane A). The second child is weaker than box #6
(`ℛ ⊆ ℛ*`): it does not identify `ℛ*` with `ℛ`. Its intended proof (see its docstring) uses
Theorem 15.28(b) and `Thm_NN_in_limit` only along subsequences admitting `r̃`, never along the
original sequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: Theorem 15.28(a) along a subsequence admitting `r̃_Rm`, `Δ = 3`.** At every limit
time `t` there is a strictly increasing `κ` such that the slice at `t` of `𝒮*(κ)`, the
complement of the set of points of smooth convergence of the subsequence `(𝒳^{κ i})` within
`𝔉 ∘ κ`, has the countable-piece cover of `SetSliceCoverAt` with exponent `Δ = 3`.

*Why true.* `Lem_tdrrm` (l.4741–4761) gives `κ` and a continuous `r̃_Rm` with
`𝒮*(κ) = {r̃ = 0}` ((b), (c)). `Prop_cover_sublevel_tdrrm` (l.4931–4935), whose proof
(l.4937–4945) uses that `r̃` is a TRUE limit along `κ`, covers
`{r̃ ≤ r} ∩ P*(x_max; A, -T)` by `C r^{-n-2+Δ-ε}` balls `P*(·; r)` centred in the sublevel;
hence Theorem 15.28(a) (l.5016) for `𝒮*(κ)`. With `Δ = 4` (`Cor_working_ass_holds`, l.5997)
and `r ≤ 1`, `r^{-n+2-ε} ≤ r^{-n+1-η}` for `η = ε < 1`; the pieces are
`U A = P*(x_max; A, -T)`, `A ∈ ℕ`, with `-T < t`. -/
def NoncollapsedRFLimitSubseqStarCoverStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t : L.limit.times),
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      SetSliceCoverAt L.flow
        {z : L.flow.SpaceTime |
          z ∉ smoothSet (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
            (L.C.reindex (Option.map κ)) ∅
            (fun o => hS.ordConnected_times (o.map κ)) (fun o => hIn (o.map κ))
            (fun o => hS.regularPartsCompatible' (o.map κ))} n 3 t

/-- **Child: `ℛ*` does not grow along subsequences**, `ℛ*(κ) ⊆ ℛ*` for every strictly
increasing `κ` (the reverse inclusion is `smoothSet_subset_comp_strictMono`, l.4549–4550).

*Why true.* Let `x ∈ ℛ*(κ)`; then `x ∈ ℛ` (Bamler II, Theorem 9.31). Pass to `κ' ⊆ κ` admitting
`r̃` (`Lem_tdrrm`). Theorem 15.28(b) along `κ'` (l.4993, `Δ ≥ 3`) gives condition
(`eq_dnu_SS_0_condition`) for `𝒮*(κ')`, so `Thm_NN_in_limit` (c) along `κ'` (l.5256–5258) gives
`r > 0` with `𝒩_x(r²) ≥ -ε₀`, a quantity of the LIMIT alone. Now let `φ` be any subsequence and
`φ' ⊆ φ` admit `r̃`; Theorem 15.28(b) along `φ'` and `Thm_NN_in_limit` (b) along `φ'`
(l.5254–5255) give `r̃_{φ'}(x) ≥ ε₀ r`. Fix `xᵢ → x` within `𝔉` (Bamler II, existence of
convergent sequences); by `Lem_tdrrm` (a), `r_Rm(x_{φ' i}) → r̃_{φ'}(x) ≥ ε₀ r`. As `φ` was
arbitrary, `liminf r_Rm(xᵢ) ≥ ε₀ r` along the ORIGINAL sequence, and
`Cl_rrm_RRstar_conv` (a) (l.4772–4779, no subsequence) gives `x ∈ ℛ*`.

*Caveat.* The argument never uses `x ∈ ℛ*(κ)` beyond `x ∈ ℛ`, so it also proves `ℛ ⊆ ℛ*`; it
does so through the along-subsequence Theorem 15.28(b), not through `Box210NullEveryStatement`. -/
def NoncollapsedRFLimitSubseqSmoothSubsetStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (κ : ℕ → ℕ), StrictMono κ →
      smoothSet (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
          (L.C.reindex (Option.map κ)) ∅
          (fun o => hS.ordConnected_times (o.map κ)) (fun o => hIn (o.map κ))
          (fun o => hS.regularPartsCompatible' (o.map κ)) ⊆
        smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'

/-- **The cover of `𝒮*` of the original sequence, closed over its two children.** -/
theorem noncollapsedRFLimitStarCover_of_children
    (hcov : NoncollapsedRFLimitSubseqStarCoverStatement)
    (hsub : NoncollapsedRFLimitSubseqSmoothSubsetStatement) :
    NoncollapsedRFLimitStarCoverStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn t
  obtain ⟨κ, hκ, hcover⟩ := hcov L hS hIn t
  have heq : smoothSet (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
        (L.C.reindex (Option.map κ)) ∅
        (fun o => hS.ordConnected_times (o.map κ)) (fun o => hIn (o.map κ))
        (fun o => hS.regularPartsCompatible' (o.map κ)) =
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible' :=
    (hsub L hS hIn κ hκ).antisymm (smoothSet_subset_comp_strictMono hκ)
  rw [heq] at hcover
  exact hcover

end RicciFlow.Bamler.Structure

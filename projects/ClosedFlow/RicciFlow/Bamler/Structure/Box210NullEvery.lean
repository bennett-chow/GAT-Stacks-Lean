/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BoxThm24b
import RicciFlow.Bamler.Structure.Box210

/-! # The null child of Theorem 2.10: `ν_{x;s}(𝒮*_s) = 0`, closed over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the null condition of l.608 for
`𝒮* = 𝒳 ∖ ℛ*`, `ℛ*` the set of points of smooth convergence of the ORIGINAL sequence within
`L.C` (pinned `smoothSet L.C ∅`, Bamler II, Definition 9.20).

`box210NullEvery_of_children` closes `Box210NullEveryStatement` over the pole mass child of
`BoxThm24b.lean` and the cover child `NoncollapsedRFLimitStarCoverStatement` below, through
the set-generic core `isMeasureZeroSubset_of_setCovers` at `Δ = 3`.

## Non-circularity

Box #6 (`ℛ ⊆ ℛ*`, `Cor_RRstar_RR`) is proved over children that include
`Box210NullEveryStatement`, so neither box #6 nor `ℛ = ℛ*` is used here.

## The subsequence issue (l.4549–4550, `Lem_tdrrm`, l.4741)

`ℛ*` may grow under passing to a subsequence. `Lem_tdrrm` gives `r̃_Rm` only along a further
subsequence `ψ`, with `r̃ = 0` on `𝒮*(ψ)` ((b)) and `r̃ > 0` on `ℛ*(ψ)` ((c)). Since
`𝒮*(ψ) ⊆ 𝒮*(orig)`, the inclusion `𝒮*(orig) ⊆ {r̃ = 0}` is NOT given by `Lem_tdrrm`: a point
where the original sequence fails to converge smoothly but `ψ` succeeds has `r̃ > 0`. A priori
the bad subsequences vary with the point, so no single `ψ` need catch all of `𝒮*(orig)`; the
inclusion holds only a posteriori, by `Cor_RRstar_RR` (`𝒮*(orig) = 𝒮 = 𝒮*(ψ)`), which is
box #6 and therefore excluded. Hence Lane A's `Thm1528NullSliceEveryStatement` (over an
`IsThm1528Radius` along a fixed `φ`) does not give the original `𝒮*` without box #6.

The cover child below avoids `r̃`: it is stated for `𝒮*(orig)` itself, with the
original-sequence radius `r_*(x) = inf over xᵢ → x within L.C of liminf r_Rm(xᵢ)`, which needs
no subsequence. See its docstring.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: Theorem 15.28(a) for `𝒮*` of the ORIGINAL sequence, `Δ = 3`, in the
Subsection 2.3 setting** (`Thm_SS_dimension_bound_limit`, l.4988–4995, with
`Prop_cover_sublevel_tdrrm`, l.4931–4935). At every limit time, the slice of
`𝒮* = 𝒳 ∖ smoothSet L.C ∅` is covered by countably many pieces, and the part of `𝒮*` in each
piece by at most `C₀ r^{-n+1-η}` neighbourhoods `P*(q; r)` centred in `𝒮*`, `0 < η < 1`.

*Why true, without `Cor_RRstar_RR`.* Let `r_*(x)` be the infimum, over all sequences
`xᵢ → x` within `L.C` (original indexing), of `liminf r_Rm(xᵢ)`. (i) `𝒮*(orig) ⊆ {r_* = 0}`:
if `r_*(x) > 0`, then for large `i` every row point close to `x` within `L.C` has
`r_Rm ≥ r_*(x) / 2`, and the chart realization of Claim 15.17(a) / Bamler II Theorem 9.31
(compactness of the rows in a uniform curvature-scale neighbourhood and uniqueness of the
limit, so along the whole sequence) makes `x` a point of smooth convergence. (ii) The proof of
Prop 15.26 bounds `{r_* ≤ r} ∩ P*(x_max; A, -T)` with the original sequence: a limit point off
the quantitative stratum `S̃^{ε, n+2-Δ}_{σ, ε}` (Prop 15.24, intrinsic to the limit) is
strongly split at a scale `≥ σ`; by the `𝔽`-convergence of the WHOLE sequence the nearby row
points are strongly split for large `i`, so Assumption 15.6 (`Cor_working_ass_holds`, l.5997,
`Δ = 4`) and Prop 15.12 give `r_Rm ≥ c σ` there, i.e. `r_* ≥ c σ`. Bamler I's basic covering of
the stratum then gives `C r^{-n-2+Δ-ε}` centres in `{r_* ≤ r}`, recentred on `𝒮*` at cost `3r`
as in `thm1528Cover_of_children` (`{r_* ≤ r} ⊇ 𝒮*`). The repository's original-sequence
sublevel cover (`exists_continuous_eventual_originalRadius_sublevel_cover`, skeleton edge
`Prop15_26_2`) is this argument. `Δ = 4` implies `Δ = 3` for `r ≤ 1`. -/
def NoncollapsedRFLimitStarCoverStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t : L.limit.times),
    SetSliceCoverAt L.flow
      {z : L.flow.SpaceTime |
        z ∉ smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} n 3 t

/-- **`ν_{x;s}(𝒮*_s) = 0` for every `x ∈ 𝒳_t` and `s < t`, closed over its children.** -/
theorem box210NullEvery_of_children (hmass : NoncollapsedRFLimitPoleMassStatement)
    (hcover : NoncollapsedRFLimitStarCoverStatement) : Box210NullEveryStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn t x s hs hst
  exact isMeasureZeroSubset_of_setCovers L.flow L.limit.conjugate L.ordConnected _ ⟨s, hs⟩
    (hmass L ⟨s, hs⟩) (hcover L hS hIn ⟨s, hs⟩) t hst x

end RicciFlow.Bamler.Structure

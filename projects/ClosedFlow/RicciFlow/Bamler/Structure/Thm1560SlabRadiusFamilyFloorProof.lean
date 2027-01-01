/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSliceRadiusFloorPosQProof
import RicciFlow.Bamler.Structure.Thm1560RowSliceChartNbhdProof

/-! # b1-ii (a slab-radius floor along one family bounds `r̃`) over one child

Bamler II Theorem 9.31 (b), (c) (smooth convergence on `ℛ` along the whole sequence); Bamler
III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_tdrrm` (a), l.4743.

`thm1560SlabRadiusFamilyFloor_of_full` proves the frozen `Thm1560SlabRadiusFamilyFloorStatement`
(b1-ii, `WeakBckwdsDevSliceRadiusFloorPosQProof.lean`) over one child.

* **Child** `Thm1560SlabRadiusSubseqToFullStatement`: a family along a subsequence `κ` of `φ`
  converging within `C` to a regular `z`, `t(z) < 0`, with slab radii eventually `≥ r > 0`,
  yields a family along the **whole** sequence `φ` converging within `C` to `z` with slab radii
  eventually `> r/2`. It does not mention the selection `(ψ, r̃)`.
* The assembly is `thm1560_ofReal_le_slabRadius_of_eventually` (proved, `Lem_tdrrm` (a)) at
  `θ = r/2`: an eventual bound `> r/2` along a whole-sequence family converging to `z` bounds
  `r̃(z) ≥ r/2`, whatever subsequence `ψ` selected `r̃`.

The window `(a, 0)`, its tail `M` and its `Setting` binders of the frozen statement are not used:
`thm1560_ofReal_le_slabRadius_of_eventually` builds its own window `(t(z) - 1, 0)` and `Setting`
(`IsLimitRowSlabLimit.exists_setting_restrict`); only `t(z) < 0` is read from `t(z) ∈ (a, 0)`.

*Refute verdict on b1-ii.* Not refuted. The two subsequences `κ` (of the family) and `ψ` (of the
selection) may be disjoint, so no row-level argument can link them; the link is the limit at the
regular point `z`, through smooth convergence along all of `φ` (`limitRowRegularStar`,
`ℛ ⊆ ℛ*`, proved). One subtle case was checked: if `t(z) > -r²/4` the cylinders `P(·; r/2)` reach
the pole time `0`, where the limit gives no smooth convergence; a curvature bubble forming in
the last instant of the `ψ` rows would cut `r_Rm` to `≈ √|t(z)| < r/2`. It is excluded by a local
continuity argument (Shi's estimates on the cylinder below, where the curvature is
`≤ (1 + o(1)) r⁻²`, bound `∂_t |Rm|`), so this does not refute the statement; it is recorded in
the child's route. No `Thm214Nash`, `hBoot`, `Box210`, all-`φ`/all-`Δ` hypothesis, `ℛ = ℛ*`,
survival, `SurvivalFloorExit` or endpoint floor is a binder here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child: a slab-radius floor along a subsequence family passes to a whole-sequence family**
(Bamler II Theorem 9.31 (b), (c); Bamler III `Cl_rrm_RRstar_conv`). For an `𝔽`-limit `(φ, R, C)`
of limit rows with tolerances tending to `0`, a regular point `z` with `t(z) < 0`, and row points
`x m` of `Z (φ (κ m))` at slab times `s m` converging within `C` to `z` with slab radii eventually
`≥ r > 0`: there are row points `a k` of `Z (φ k)`, for **every** `k`, converging within `C` to
`z`, with slab radii eventually `> r/2`.

*Why true (route).* Along `κ`, `|Rm| ≤ r⁻²` on the two-sided cylinders `P(x m; r')`, `r' < r`,
of the slabs. By Theorem 9.31 these converge into the regular part, so the limit has
`|Rm| ≤ r⁻²` on `P(z; 3r/4) ∩ {t < 0}`, which lies in `ℛ`. On `ℛ` the convergence is smooth along
the whole sequence `φ` (`limitRowRegularStar`, `ℛ ⊆ ℛ*` on windows with their `Setting`), so
there are row points `a k → z` for every `k` (Theorem 9.31, as in
`Thm1560RowApproximationProof`), and on the images of compact subsets of
`P(z; 3r/4) ∩ {t ≤ -δ}` the rows have `|Rm| ≤ (1 + o(1)) r⁻²`; by first exit along row curves,
`P(a k; 5r/8) ∩ {t ≤ -δ}` lies in those images. If the cylinder reaches the pole time, the last
stretch `[-δ, 0]` is covered by a continuity argument: Shi's local estimates on the cylinder
below give `|∂_t |Rm|| ≤ C r⁻⁴`, so `|Rm| ≤ 2 r⁻²` persists over time `δ ≪ r²`. Hence
`r_Rm(a k) ≥ 5r/8 > r/2` eventually.

*Refute verdict.* Survives. Not vacuous: static flat rows. Without regularity of `z` it fails
(a row family can approach a singular point along `κ` with radii bounded below only along `κ`
if the other rows carry a bubble there; regularity of the limit excludes this). Without
`t(z) < 0` the point sits on the singleton pole slice. The factor `1/2` absorbs the boundary of
the limit cylinder. -/
def Thm1560SlabRadiusSubseqToFullStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (s : ℕ → ℝ) (x : ∀ m, (Z (φ (κ m))).M)
        (z : R.flow.SpaceTime), z ∈ R.flow.regularPart → (z.time : ℝ) < 0 →
        LimitRowPointsConvergeWithin C κ s x z →
      ∀ r : ℝ, 0 < r →
        (∀ᶠ m in atTop, ENNReal.ofReal r ≤ selbrSlabRadius Z R (φ (κ m)) (x m) (s m)) →
        ∃ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C z a ∧
          ∀ᶠ k in atTop,
            ENNReal.ofReal (r / 2) < selbrSlabRadius Z R (φ k) (a k).point.val (a k).time

/-- **b1-ii over the whole-sequence child.** The child gives a whole-sequence family `a k → z`
with slab radii eventually `> r/2`; `thm1560_ofReal_le_slabRadius_of_eventually` (`Lem_tdrrm`
(a)) then gives `r̃(z) ≥ r/2`. -/
theorem thm1560SlabRadiusFamilyFloor_of_full
    (hfull : Thm1560SlabRadiusSubseqToFullStatement.{u} E) :
    Thm1560SlabRadiusFamilyFloorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ ψ Rad hRad a M _ _ κ hκ s x z hz hzt hconv r hr hev
  obtain ⟨b, hb, hbev⟩ := hfull Y Z hlim φ R C hZ κ hκ s x z hz hzt.2 hconv r hr hev
  exact thm1560_ofReal_le_slabRadius_of_eventually hlim hZ hRad hzt.2 hb hbev

end RicciFlow.Bamler.Structure

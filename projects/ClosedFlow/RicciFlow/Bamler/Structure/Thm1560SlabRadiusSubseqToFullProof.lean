/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusFamilyFloorProof
import RicciFlow.Bamler.Structure.Thm1560RegularKernelApproxProof

/-! # The subsequence-to-whole-sequence slab-radius child, over one transfer child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31 (b), (c));
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_tdrrm` (a), l.4743, and
`Cl_rrm_RRstar_conv`.

`thm1560SlabRadiusSubseqToFull_of_transfer` proves the frozen
`Thm1560SlabRadiusSubseqToFullStatement` (`Thm1560SlabRadiusFamilyFloorProof.lean`) over one
open child.

* **Child** `Thm1560SlabRadiusFamilyTransferStatement` (**open**): the radius floor of a
  family along a subsequence `κ` passes to **every** whole-sequence family converging to the
  same regular point `z`, `t(z) < 0`, with the loss `r ↦ r/2`.
* **Existence** of a whole-sequence family `a k → z` is the proved
  `exists_limitRowPointConverges` (`Thm1560RegularKernelApproxProof.lean`, Bamler II, existence
  of converging sequences); it holds at every point of the limit.

*Refute notes on the frozen statement.* Not refuted. (1) Not vacuous: static flat rows have
radius `⊤`. (2) The family `a` must run along the whole sequence; this is supplied by
existence, so the content is the radius floor alone. (3) The pole case `t(z) > -r²/4`: the
two-sided cylinders `P(a k; r/2)` of the slab reach time `0`, where the limit carries no smooth
convergence. A curvature bubble formed in the time `[-δₖ, 0]`, `δₖ → 0`, of the rows outside
`κ` would be invisible in the limit, but it is excluded by pseudolocality: at time `-δₖ` the
rows are `C^∞`-close, near `a k`, to a region of the limit with `|Rm| ≤ r⁻²` (Theorem 9.31
along the whole sequence on `ℛ`, `limitRowRegularStar`), noncollapsed by the entropy bound,
hence almost Euclidean at a small fixed scale; pseudolocality then bounds `|Rm|` on
`[-δₖ, 0]`, and Shi's estimates make the bound `(1 + o(1)) r⁻²`. So the difficulty there is
analytic, not a counterexample. No `Thm214Nash`, `hBoot`, `Box210` nullity, all-`φ`/all-`Δ`
hypothesis, `ℛ = ℛ*`, survival, `SurvivalFloorExit`, endpoint floor or static-limit times clause
is a binder here.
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
/-- **Child: a slab-radius floor along a subsequence family transfers to every whole-sequence
family at the same regular point** (Bamler II Theorem 9.31 (b), (c) on `ℛ`; Bamler III
`Cl_rrm_RRstar_conv`). For an `𝔽`-limit `(φ, R, C)` of limit rows with tolerances tending to
`0`, a regular point `z`, `t(z) < 0`, row points `x m` of `Z (φ (κ m))` at times `s m`
converging within `C` to `z` with slab radii eventually `≥ r > 0`, and **any** row points
`a k` of `Z (φ k)`, for every `k`, converging within `C` to `z`: the slab radii at `a k` are
eventually `> r/2`.

*Why true (route).* Along `κ` the rows have `|Rm| ≤ r'⁻²` on the two-sided slab cylinders
`P(x m; r')`, `r' < r`; by Theorem 9.31 the limit has `|Rm| ≤ r⁻²` on
`P(z; 3r/4) ∩ {t < 0} ⊆ ℛ`. On `ℛ` the convergence is smooth along the whole sequence
(`limitRowRegularStar`), and `a k` stays close to the image of `z` under the glued maps
(`limitRowCentreVaryingAlong`); so on images of compact pieces of
`P(z; 3r/4) ∩ {t ≤ -δ}` the rows `φ k` have `|Rm| ≤ (1 + o(1)) r⁻²`, and these images contain
`P(a k; 5r/8) ∩ {t ≤ -δ}` eventually. If the cylinder reaches the pole time, the stretch
`[-δ, 0]` is covered by pseudolocality and Shi's estimates (see the module docstring). Hence
`r_Rm(a k) ≥ 5r/8 > r/2` eventually.

*Refute notes.* Not vacuous (static flat rows). Stronger than the frozen parent only in that
`a` is arbitrary; any two whole-sequence families converging to `z ∈ ℛ*` are eventually close
in the row metrics (Theorem 9.31 (c)), so the radius at one controls the other up to the loss
absorbed in `r/2`. Without regularity of `z` it fails (a bubble on the rows outside `κ`). -/
def Thm1560SlabRadiusFamilyTransferStatement : Prop :=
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
        ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C z a →
          ∀ᶠ k in atTop,
            ENNReal.ofReal (r / 2) < selbrSlabRadius Z R (φ k) (a k).point.val (a k).time

/-- **`Thm1560SlabRadiusSubseqToFullStatement` over the transfer child.** A whole-sequence
family `a k → z` exists (`exists_limitRowPointConverges`); the transfer child gives its slab
radii eventually `> r/2`. -/
theorem thm1560SlabRadiusSubseqToFull_of_transfer
    (htr : Thm1560SlabRadiusFamilyTransferStatement.{u} E) :
    Thm1560SlabRadiusSubseqToFullStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ s x z hz hzt hconv r hr hev
  obtain ⟨a, ha, -⟩ := exists_limitRowPointConverges hZ z
  exact ⟨a, ha, htr Y Z hlim φ R C hZ κ hκ s x z hz hzt hconv r hr hev a ha⟩

end RicciFlow.Bamler.Structure

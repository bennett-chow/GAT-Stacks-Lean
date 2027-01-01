/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRegularStarAdapter
import RicciFlow.Bamler.MetricFlow.SmoothSetTimeRestriction
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # `R ⊆ R*` below the final time for a general `T_∞`, closed over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Corollary `Cor_RRstar_RR` (l.5264),
from Theorem `Thm_NN_in_limit` (l.5245) and Theorem `Thm_SS_dimension_bound_limit` (l.4988);
Theorem 2.5 (`Thm_R_RR_star_intro`, l.534). Bamler I, arXiv:2008.07093v3, Theorem 10.2
(`ε`-regularity); Bamler II, existence of converging sequences and Definition 9.20.

The frozen `NoncollapsedRegularSubsetStarStatement E` (`NoncollapsedRegularStarAdapter`) is
closed here (`noncollapsedRegularSubsetStar_of_children`) over two children, for an arbitrary
`𝔽`-limit `NoncollapsedFLimit S`, whose limit times `(-T_∞, T]` allow `T_∞ < ∞`.

Route: for `x ∈ R` with `t(x) < T`, take row points `x_i → x` within the correspondence
(`exists_pointConvergesWithin_of_full_times`). The rows' curvature radii at `x_i` have positive
`liminf` (child 1), so the rows carry charts with the bounds of Definition 9.20 at one scale
(child 2), and `isSmoothAt_of_eventually_chart_bounds` gives `x ∈ R*`; the terminal clause of
Definition 9.20 is vacuous because `T` is a later limit time.

## Children

* `NoncollapsedRadiusTransferStatement E` (**child 1**, the general-`T_∞` curvature-radius
  transfer; `Thm_NN_in_limit` (a), (b), (c) with `Thm_SS_dimension_bound_limit` (b) and
  Bamler I, Theorem 10.2).
* `NoncollapsedChartRealizationStatement E` (**child 2**, chart realization of
  Definition 9.20 from a radius floor, l.5304 and `Lem_tdrrm`).

## Relation to Lane B

Lane B's `LimitRowWindowRadiusTransferStatement` and `BadRowWindowRadiusTransferStatement`
(`T_∞ = ∞`) have the same hypotheses and conclusion with `NoncollapsedFLimit S` replaced by a
slab window `Ioo a 0` of limit rows or bad rows, the time-wise set `{T}` by `∅ ∩ Ioo a 0`, and
the bound `t(x) < T` supplied by the window. They are not literal instances of child 1, since
a window limit is not a `NoncollapsedFLimit` (it has no final slice); the relation is the shared
proof, recorded in the docstring of `NoncollapsedRadiusTransferStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ENNReal NNReal Manifold
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace ClosedPointedRicciSequence

/-- The time domain of the `k`-th row as a real time interval, with the interior of the
domain as its regular times. -/
def timeInterval (S : ClosedPointedRicciSequence.{u} E) (k : ℕ) : RealTimeInterval where
  carrier := S.domain k
  regular := interior (S.domain k)
  initial := S.time
  initial_mem := (S.isGreatest k).1
  regular_subset := interior_subset
  regular_isOpen := isOpen_interior
  regular_mem_nhds := fun ht => mem_interior_iff_mem_nhds.mp ht

/-- The `k`-th row as a Ricci flow solution on its time interval: its metric family
`g_{k,t}`. Its curvature radius is Bamler's `r_Rm` (Bamler I, Definition 10.1). -/
def solution (S : ClosedPointedRicciSequence.{u} E) (k : ℕ) :
    SolutionOn (I := 𝓘(ℝ, E)) (M := S.M k) (S.timeInterval k) :=
  ⟨⟨S.metric k⟩⟩

/-- The rows are solutions in the sense of `IsSolutionOn`: the domains are intervals of
positive length (left-open, with greatest time `T`). -/
theorem isSolutionOn_solution (S : ClosedPointedRicciSequence.{u} E) (k : ℕ) :
    IsSolutionOn (S.solution k) := by
  obtain ⟨s, hs, hlt⟩ := S.leftOpen k S.time (S.isGreatest k).1
  exact RicciFlow.Geometry.Flow.IsRicciFlowOn.isSolutionOn_of_ordConnected
    (S := S.solution k) (S.isRicciFlowOn k) (S.ordConnected k) hlt
    ((S.ordConnected k).out hs (S.isGreatest k).1)

end ClosedPointedRicciSequence

variable [NeZero (Module.finrank ℝ E)]

/-- The point of the `k`-th row manifold under a point of the `k`-th row of an `𝔽`-limit. -/
def NoncollapsedFLimit.rowPoint {S : ClosedPointedRicciSequence.{u} E} (L : NoncollapsedFLimit S)
    (k : ℕ) (z : (L.pairs (some k)).flow.SpaceTime) : S.M (L.subsequence k) :=
  z.point.val

/-- The curvature radius of the `k`-th row of an `𝔽`-limit at a row point, at its own time. -/
def NoncollapsedFLimit.rowRadius {S : ClosedPointedRicciSequence.{u} E} (L : NoncollapsedFLimit S)
    (k : ℕ) (z : (L.pairs (some k)).flow.SpaceTime) : ℝ≥0∞ :=
  curvatureRadius (S.solution (L.subsequence k)) (L.rowPoint k z) z.time

/-! ## The children -/

/-- **Child 1: curvature-radius transfer for a general final time** (Bamler III
`Thm_NN_in_limit` (a), (b), (c), l.5245; `Thm_SS_dimension_bound_limit` (b), l.4988;
`Cor_RRstar_RR`, l.5264; Bamler I, Theorem 10.2). Under the noncollapsing bound, if `x` is a
regular point of an `𝔽`-limit with `t(x) < T` and `x_i → x` within the correspondence, then the
curvature radii `r_Rm(x_i)` of the rows (at the times of `x_i`) have positive `liminf` along the
whole subsequence.

*Why true.* By `Thm_NN_in_limit` (c) and `Thm_SS_dimension_bound_limit` (b) (condition
`eq_dnu_SS_0_condition` holds for a.e. `r`), there is `r > 0` with `[t(x) - r², t(x)] ⊆ I_∞`
and `𝒩_x(r²) ≥ -ε/2`, `ε` the constant of Bamler I, Theorem 10.2. By (a) (which holds for the
whole sequence by `Cor_RRstar_RR`: every subsequence has a further one allowing `Lem_tdrrm`, and
the limit `𝒩_x(r²)` does not depend on it), `𝒩_{x_i}(r²) ≥ -ε` for large `i`. Since
`t(x) - r² ∈ I_∞ = (-T_∞, T]`, eventually `[t_i - r², t_i] ⊆ I_i`, and Theorem 10.2 gives
`r_Rm(x_i) ≥ ε r`. Here `T_∞` enters only through `t(x) - r² ∈ I_∞`. Noncollapsing gives the
lower entropy bound needed for (a) (Bamler III l.4476–4493, `Lem_conv_P_star`,
`Prop_NN_variation_bound`). With `T_∞ = ∞` and a slab window in place of `{T}`, the same
argument is Lane B's `badRowWindowRadiusTransfer_of_nashTransfer`. -/
def NoncollapsedRadiusTransferStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ), S.IsNoncollapsed τ₀ Y₀ →
    ∀ (L : NoncollapsedFLimit S) (X : ∀ o, (L.pairs o).flow.SpaceTime),
      X none ∈ L.limit.flow.regularPart → ((X none).time : ℝ) < S.time →
      L.correspondence.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
        {S.time} →
      0 < liminf (fun k => L.rowRadius k (X (some k))) atTop

/-- **Child 2: chart realization of Definition 9.20 from a radius floor** (Bamler III l.5304,
`Lem_tdrrm`, and l.5277). Under the noncollapsing bound, row points `x_i → x` within the
correspondence, with `t(x) < T` and curvature radii of positive `liminf`, carry for large `i`
regular charts of the rows with the bounds of Definition 9.20 at one scale `r`, on the two-sided
window `[t_i - r², t_i + r²]`.

*Why true.* Shrink `r` below the radius `liminf` and so that `t(x) + r² < T` and
`t(x) - r² ∈ I_∞`; eventually `[t_i - r², t_i + r²] ⊆ I_i` lies in the interior of the row
domain (here `t(x) < T` is essential: at `t(x) = T` no two-sided window exists). The charts are
the support charts of the rows (the conjugate heat kernel of a compact connected Ricci flow has
full support), the curvature clause is the two-sided radius bound, the relative compactness is
compactness of the rows, and the volume clause `|B(x_i, r/2)| ≥ α` is the noncollapsing at `x_i`
from the entropy lower bound at `x_i` (`Lem_conv_P_star`, `Prop_NN_variation_bound`, and
Bamler I, Theorem 8.1). The `T_∞ = ∞` analogue is Lane B's
`LimitRowWindowChartRealizationStatement`. -/
def NoncollapsedChartRealizationStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ), S.IsNoncollapsed τ₀ Y₀ →
    ∀ (L : NoncollapsedFLimit S) (X : ∀ o, (L.pairs o).flow.SpaceTime),
      ((X none).time : ℝ) < S.time →
      L.correspondence.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
        {S.time} →
      0 < liminf (fun k => L.rowRadius k (X (some k))) atTop →
      ∃ r α : ℝ, 0 < r ∧ 0 < α ∧ ∀ᶠ k in atTop,
        ∃ (ψ : (L.pairs (some k)).flow.RegularChart) (y : ψ.Carrier)
          (ht : ((X (some k)).time : ℝ) ∈ ψ.times),
          ψ.toSpaceTime (y, ⟨_, ht⟩) = X (some k) ∧
          (ψ.toChartFlow y (X (some k)).time).Bounds r α ∧
          Icc (((X (some k)).time : ℝ) - r ^ 2) ((X (some k)).time + r ^ 2) ⊆ ψ.openTimes

/-! ## Non-vacuity of child 1 -/

/-- **The hypotheses of child 1 are met at every regular point below `T`**: every point of the
limit has row points converging to it within the correspondence (Bamler II, existence of
converging sequences), with eventually the same time. -/
theorem NoncollapsedFLimit.exists_pointConvergesWithin {S : ClosedPointedRicciSequence.{u} E}
    (L : NoncollapsedFLimit S) (z : L.limit.flow.SpaceTime) :
    ∃ X : ∀ o, (L.pairs o).flow.SpaceTime, X none = z ∧
      L.correspondence.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
        {S.time} ∧
      ∀ᶠ k in atTop, ((X (some k)).time : ℝ) = z.time :=
  L.setting.converges.exists_pointConvergesWithin_of_full_times (L.setting.ordConnected none)
    (fun k => L.setting.fullyDefined (some k)) (fun k => (L.nontrivial (some k)).nonempty)
    L.setting.hConcentrated z

/-- **Each term in child 1 is positive** (compactness of the rows): the content of child 1 is
the uniform floor along the sequence, not the positivity of single radii. -/
theorem NoncollapsedFLimit.rowRadius_pos {S : ClosedPointedRicciSequence.{u} E}
    (L : NoncollapsedFLimit S) (k : ℕ) (z : (L.pairs (some k)).flow.SpaceTime) :
    0 < L.rowRadius k z :=
  curvatureRadius_pos (S.solution (L.subsequence k)) (S.isSolutionOn_solution _)
    ((L.pairs (some k)).subset z.time.2) _

/-! ## The closure -/

/-- **`R ⊆ R*` below the final time (`Cor_RRstar_RR`), closed over the radius transfer and the
chart realization.** -/
theorem noncollapsedRegularSubsetStar_of_children
    (htr : NoncollapsedRadiusTransferStatement.{u} E)
    (hreal : NoncollapsedChartRealizationStatement.{u} E) :
    NoncollapsedRegularSubsetStarStatement.{u} E := by
  intro S τ₀ Y₀ hnc L z hz
  obtain ⟨hreg, hlt⟩ := hz
  obtain ⟨X, hX, hconv, -⟩ := L.exists_pointConvergesWithin z
  subst hX
  obtain ⟨r, α, hr, hα, hc⟩ := hreal S τ₀ Y₀ hnc L X hlt hconv
    (htr S τ₀ Y₀ hnc L X hreg hlt hconv)
  exact isSmoothAt_of_eventually_chart_bounds X hconv ⟨S.time, L.times_greatest.1, hlt⟩
    hr hα hc

/-- **Theorem 2.5 below the final time (`R* = R`), closed over the same two children.** -/
theorem noncollapsedRegularStar_of_children
    (htr : NoncollapsedRadiusTransferStatement.{u} E)
    (hreal : NoncollapsedChartRealizationStatement.{u} E) :
    NoncollapsedRegularStarStatement.{u} E :=
  noncollapsedRegularStar_of_subset (noncollapsedRegularSubsetStar_of_children htr hreal)

end RicciFlow.Bamler.Structure

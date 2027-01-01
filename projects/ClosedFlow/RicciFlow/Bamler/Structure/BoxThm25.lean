/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityGeneric
import RicciFlow.Bamler.MetricFlow.OriginalNoncollapseChart
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.SmoothSetTimeRestriction
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Checks.ClaudeC.NoncollapsedRFLimitStatements001

/-! # ConeALE box #6 (`bamStruct_thm_2_5`): `ℛ ⊆ ℛ*` in the setting of Bamler III, §2.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.5 (`Thm_R_RR_star_intro`, l.534)
in the setting of Subsection 2.3 (Theorem 2.14, `Thm_more_general_F_limit`, l.666–671), via
Corollary `Cor_RRstar_RR` (l.5264) and Theorem `Thm_NN_in_limit` (a), (c) (l.5245); Bamler I,
arXiv:2008.07093v3, Theorem 10.2 (`ε`-regularity); Bamler II, Definition 9.20.

`bamStruct_thm_2_5_of_children` closes `BamStructBoxes.bamStruct_thm_2_5_Statement` over ONE
named child, `RFLimitNashTransferStatement n`, the analogue in this setting of Lane B's frozen
core `NashTransferCoreStatement E` (same conclusion, the rows being the rows of the setting).

## Why not Lane B's core or the closed-flow chain directly

Both require pole-based rows: `NashSupportRow` and `ClosedPointedRicciSequence.pair` are support
pairs of the conjugate heat KERNEL `ν_{p, t₀; ·}` based at a pole at the GREATEST time of a closed
domain. The rows of `NoncollapsedRFLimit` are support pairs of ARBITRARY conjugate heat flows
`μ_i` on the OPEN interval `(-T_i, 0)`; the noncollapsing is `𝒩_{(μ_{i,t})}(τ₀) ≥ -Y₀`, not a
pole bound. Truncating to `[a, t₁]` with `t₁ < 0` does not help: the truncated row pair is the
support pair of `μ_i`, not of a kernel at a pole. So the core is restated for these rows.

## Proved here (no further children)

* `NoncollapsedRFLimit.exists_rowRegularChart`: a row point with curvature radius `> n ρ`, a
  two-sided window in `(-T_k, 0)` and a Nash floor carries a regular chart of the row pair with
  the bounds of Definition 9.20 (the chart of `regularChartOfRicciFlowOn`, carried by the
  full-support identification of `μ_k`).
* The `ε`-regularity step (`exists_entropy_regularity_scale_model`), the choice of scale, the
  point approximation and the assembly through `isSmoothAt_of_eventually_chart_bounds`, with the
  standing assumptions supplied by `NoncollapsedRFLimit.toSetting` (`W = ∅`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold
namespace RicciFlow.Bamler.Structure

/-- `(-T, 0)` is open. -/
theorem isOpen_limitTimes (T : ℝ≥0∞) : IsOpen (limitTimes T) :=
  (isOpen_lt continuous_id continuous_const).inter
    (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- The time domain `(-T_i, 0)` of the `i`-th row as a real time interval (open, so every time
is regular). -/
def rowTimeInterval (i : ℕ) : RealTimeInterval where
  carrier := limitTimes (L.toSmoothSeq.T i)
  regular := limitTimes (L.toSmoothSeq.T i)
  initial := -τ₀
  initial_mem := ⟨by linarith [L.τ₀_pos], by rw [neg_neg]; exact L.τ₀_lt i⟩
  regular_subset := subset_rfl
  regular_isOpen := isOpen_limitTimes _
  regular_mem_nhds := fun h => (isOpen_limitTimes _).mem_nhds h

/-- The `i`-th row as a Ricci flow solution on `(-T_i, 0)`. -/
def rowSolution (i : ℕ) :
    SolutionOn (I := 𝓡 n) (M := L.toSmoothSeq.M i) (L.rowTimeInterval i) :=
  ⟨⟨L.g i⟩⟩

/-- The point of `M_i` under a point of the `i`-th row pair. -/
def rowPoint (i : ℕ) (z : (L.pairs (some i)).flow.SpaceTime) : L.toSmoothSeq.M i :=
  z.point.val

/-- Bamler's curvature radius `r_Rm` of the `i`-th row at a row point, at its own time. -/
def rowRadius (i : ℕ) (z : (L.pairs (some i)).flow.SpaceTime) : ℝ≥0∞ :=
  curvatureRadius (L.rowSolution i) (L.rowPoint i z) z.time

/-- **One regular chart of a row.** At a point `z` of the `k`-th row pair, a curvature radius
`> n ρ`, a backward slab `[t - r², t]` with `ρ ≤ 2r` and a two-sided window `[t - ρ², t + ρ²]`
in `(-T_k, 0)`, and a Nash floor `-B` at scale `r²` give a regular chart of the row pair through
`z` with the bounds of Definition 9.20 at scale `ρ` and volume constant `c_n e^{-B} (ρ/2)^n`. -/
theorem exists_rowRegularChart (k : ℕ) (z : (L.pairs (some k)).flow.SpaceTime) {ρ r B : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ 2 * r)
    (hcurv : ENNReal.ofReal ((n : ℝ) * ρ) < L.rowRadius k z)
    (hslab : Icc ((z.time : ℝ) - r ^ 2) z.time ⊆ limitTimes (L.toSmoothSeq.T k))
    (hwin : Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ limitTimes (L.toSmoothSeq.T k))
    (hN : -B ≤ pointedNashEntropy (L.g k) (L.K k) (z.time - r ^ 2) z.time (L.rowPoint k z)) :
    ∃ (ψ : (L.pairs (some k)).flow.RegularChart) (y : ψ.Carrier)
      (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = z ∧
      (ψ.toChartFlow y z.time).Bounds ρ
        (noncollapseVolumeConstant n * Real.exp (-B) * (ρ / 2) ^ n) ∧
      Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ ψ.openTimes := by
  have hscale : (ρ / 2) ^ 2 ≤ r ^ 2 := by nlinarith
  have hv := regularChartOfRicciFlowOn_bounds_of_entropy_curvatureRadius (L.rowSolution k)
    (limitTimes_ordConnected _) interior_subset (limitTimes_leftOpen _)
    (L.toSmoothSeq.isRicciFlowOn k) (L.toSmoothSeq.isKernel k) (L.rowPoint k z) hρ hscale
    hslab hcurv hwin hN
  let iso : FlowIsometry (L.toSmoothSeq.rowFlow k) (L.pairs (some k)).flow :=
    (ofConjugateHeatFlowSupportFlowIsometry (L.toSmoothSeq.μ k) subset_rfl
      fun t => L.row_support_eq_univ k ⟨t, t.2⟩).symm
  refine ⟨(regularChartOfRicciFlowOn (limitTimes_ordConnected _) (limitTimes_leftOpen _)
      (L.toSmoothSeq.isRicciFlowOn k) (L.toSmoothSeq.isKernel k)).mapFlowIsometry iso,
    L.rowPoint k z, z.time.2, rfl, hv.2.1, hv.2.2⟩

end NoncollapsedRFLimit

/-! ## The children -/

/-- **Child 1: the curvature-radius transfer in the setting of Bamler III, §2.3** (frozen;
`Cor_RRstar_RR`, l.5264, with `Thm_NN_in_limit` (a), (c), l.5245, `Thm_SS_dimension_bound_limit`
(b), l.4988, and Bamler I, Theorem 10.2, transferred by Theorem 2.14, l.666–671). If `x_∞` is a
regular point of the limit and `x_k → x_∞` within `𝔉` (time-wise set `∅`), the curvature radii
`r_Rm(x_k)` of the rows at the times of `x_k` have positive `liminf` along the whole sequence.

*Why true.* No pole is used. By (2.13), `𝒩_{(μ_{k,t})}(τ₀) ≥ -Y₀` (l.660–662), and
`Lem_conv_P_star` with `Prop_NN_variation_bound`, points converging within `𝔉` have a uniform
lower bound on their pointed Nash entropies at bounded scales. With that bound, `Thm_NN_in_limit`
(a) (whole sequence, by `Cor_RRstar_RR`) and (c) give `r > 0` with `𝒩_{x_k,t_k}(r²) ≥ -ε` for
large `k`, `ε` the constant of Bamler I, Theorem 10.2, and the backward window in `(-T_k, 0)`;
Theorem 10.2 gives `r_Rm(x_k) ≥ ε r`. This is the argument of Lane B's core
(`NashTransferCoreStatement`, `noncollapsedRadiusTransfer_of_nashTransferCore`) with the pole
bound replaced by (2.13); `noncollapsedRFLimitRadiusTransfer_of_nashTransfer` below makes the
last step formal. -/
def NoncollapsedRFLimitRadiusTransferStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (X : ∀ o, (L.pairs o).flow.SpaceTime), X none ∈ L.flow.regularPart →
    L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅ →
    0 < liminf (fun k => L.rowRadius k (X (some k))) atTop

/-- **Child 2: a Nash-entropy floor at converging row points** (the noncollapsing input of the
chart realization, Bamler III l.5277, `Lem_conv_P_star`, `Prop_NN_variation_bound`, in the
setting of §2.3). If `x_∞` is a regular point of the limit and `x_k → x_∞` within `𝔉`, there
are `r > 0` and `B` such that for large `k` the window `[t_k - r², t_k]` lies in `(-T_k, 0)` and
`𝒩_{x_k, t_k}(r²) ≥ -B`.

*Why true.* Take `r` with `t(x_∞) - 2r² ∈ (-T_∞, 0)`; the window lies in `(-T_k, 0)` eventually
by convergence on compact time-intervals. The lower bound is the uniform entropy bound of
`Lem_conv_P_star` and `Prop_NN_variation_bound` from (2.13), `𝒩_{(μ_{k,t})}(τ₀) ≥ -Y₀` (l.660–662),
used in the proof of child 1; it is also implied by child 1's source statement
(`noncollapsedRFLimitNashFloor_of_nashTransfer`). -/
def NoncollapsedRFLimitNashFloorStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (X : ∀ o, (L.pairs o).flow.SpaceTime), X none ∈ L.flow.regularPart →
    L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅ →
    ∃ r B : ℝ, 0 < r ∧ ∀ᶠ k in atTop,
      Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆
          limitTimes (L.toSmoothSeq.T k) ∧
        -B ≤ pointedNashEntropy (L.g k) (L.K k) (((X (some k)).time : ℝ) - r ^ 2)
          (X (some k)).time (L.rowPoint k (X (some k)))

/-- **A common source for both children: the Nash-entropy transfer in the setting of §2.3**
(the analogue of Lane B's frozen `NashTransferCoreStatement E`, `Thm_NN_in_limit` (a), (c),
l.5245, with `Cor_RRstar_RR`, l.5264, by Theorem 2.14, l.666–671). If `x_∞` is regular and
`x_k → x_∞` within `𝔉`, for every `ε > 0` there is `r > 0` such that for large `k` the window
`[t_k - r², t_k]` lies in `(-T_k, 0)` and `𝒩_{x_k, t_k}(r²) ≥ -ε`.

*Why true.* As for the core (`nashTransferCore_of_children`): (c) with
`Thm_SS_dimension_bound_limit` (b) gives a good scale `r` with `𝒩_{x_∞}(r²) ≥ -ε/2`, and (a)
gives `𝒩_{x_k,t_k}(r²) → 𝒩_{x_∞}(r²)`; the uniform lower bound needed in (a) comes from (2.13)
and `Lem_conv_P_star`, not from a pole. -/
def RFLimitNashTransferStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (X : ∀ o, (L.pairs o).flow.SpaceTime), X none ∈ L.flow.regularPart →
    L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅ →
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop,
      Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆
          limitTimes (L.toSmoothSeq.T k) ∧
        -ε ≤ pointedNashEntropy (L.g k) (L.K k) (((X (some k)).time : ℝ) - r ^ 2)
          (X (some k)).time (L.rowPoint k (X (some k)))

/-- **Child 1 from the Nash-entropy transfer** (Bamler I, Theorem 10.2): `𝒩_{x_k,t_k}(r²) ≥ -ε`
on the window gives `r_Rm(x_k) ≥ ε r`. -/
theorem noncollapsedRFLimitRadiusTransfer_of_nashTransfer {n : ℕ} [NeZero n]
    (h : RFLimitNashTransferStatement n) : NoncollapsedRFLimitRadiusTransferStatement n := by
  intro Y₀ τ₀ Tinf L X hx hconv
  obtain ⟨ε, hε, -, hrad⟩ :=
    exists_entropy_regularity_scale_model.{0} (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨r, hr, hev⟩ := h L X hx hconv ε hε
  have hrad' : ∀ᶠ k in atTop, ENNReal.ofReal (ε * r) ≤ L.rowRadius k (X (some k)) := by
    filter_upwards [hev] with k hk
    exact hrad (L.toSmoothSeq.M k) (L.rowTimeInterval k) (L.rowSolution k)
      (limitTimes_ordConnected _) interior_subset (L.toSmoothSeq.isRicciFlowOn k) (L.K k)
      (L.toSmoothSeq.isKernel k) _ _ r hr hk.1 hk.2
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * r) := ENNReal.ofReal_pos.mpr (mul_pos hε hr)
  exact hpos.trans_le (le_liminf_of_le (by isBoundedDefault) hrad')

/-- **Child 2 from the Nash-entropy transfer** (take `ε = 1`). -/
theorem noncollapsedRFLimitNashFloor_of_nashTransfer {n : ℕ} [NeZero n]
    (h : RFLimitNashTransferStatement n) : NoncollapsedRFLimitNashFloorStatement n := by
  intro Y₀ τ₀ Tinf L X hx hconv
  obtain ⟨r, hr, hev⟩ := h L X hx hconv 1 one_pos
  exact ⟨r, 1, hr, hev⟩

/-! ## The closure -/

/-- **ConeALE box #6 (`bamStruct_thm_2_5`, Bamler III Theorem 2.5 in the setting of §2.3):
`ℛ ⊆ ℛ*`, closed over the radius transfer and the Nash floor.** -/
theorem bamStruct_thm_2_5_of_children
    (htr : ∀ n [NeZero n], NoncollapsedRFLimitRadiusTransferStatement n)
    (hfl : ∀ n [NeZero n], NoncollapsedRFLimitNashFloorStatement n) :
    BamStructBoxes.bamStruct_thm_2_5_Statement := by
  intro n _ Y₀ τ₀ Tinf L hI hIn hcompat x hx
  have hS := L.toSetting (empty_subset L.J)
  obtain ⟨X, hX, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated x
  subst hX
  obtain ⟨c, hc0, hc, hclt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (htr n L X hx hconv)
  have hcpos : 0 < c := ENNReal.ofReal_pos.mp hc
  obtain ⟨r, B, hr, hev⟩ := hfl n L X hx hconv
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have htL : ((X none).time : ℝ) ∈ limitTimes Tinf := L.limit.subset (X none).time.2
  have ht0 : ((X none).time : ℝ) < 0 := htL.1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  let ρ : ℝ := min (c / (2 * n)) (min r (min 1 (-((X none).time : ℝ) / 2)))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min hr (lt_min one_pos (by linarith)))
  have hρ1 : ρ ≤ c / (2 * n) := min_le_left _ _
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ ≤ -((X none).time : ℝ) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsq : ρ ^ 2 < -((X none).time : ℝ) := by nlinarith
  have hnρ : (n : ℝ) * ρ ≤ c := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hρ1
    nlinarith
  refine isSmoothAt_of_eventually_chart_bounds X hconv (limitTimes_exists_gt htL) hρ
    (by have := noncollapseVolumeConstant_pos n; positivity : (0 : ℝ) <
      noncollapseVolumeConstant n * Real.exp (-B) * (ρ / 2) ^ n) ?_
  filter_upwards [hev, eventually_lt_of_lt_liminf hclt, htime.eventually (eventually_lt_nhds
    (show ((X none).time : ℝ) < -ρ ^ 2 by linarith))] with k hk hkc hk2
  obtain ⟨hslab, hN⟩ := hk
  have hcurv : ENNReal.ofReal ((n : ℝ) * ρ) < L.rowRadius k (X (some k)) :=
    (ENNReal.ofReal_le_ofReal hnρ).trans_lt hkc
  have hlow : ((X (some k)).time : ℝ) - r ^ 2 ∈ limitTimes (L.toSmoothSeq.T k) :=
    hslab ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩
  have hwin : Icc (((X (some k)).time : ℝ) - ρ ^ 2) ((X (some k)).time + ρ ^ 2) ⊆
      limitTimes (L.toSmoothSeq.T k) := by
    intro y hy
    have hρr2 : ρ ^ 2 ≤ r ^ 2 := by nlinarith
    refine ⟨by linarith [hy.2], ?_⟩
    exact (ENNReal.ofReal_le_ofReal (by linarith [hy.1])).trans_lt hlow.2
  exact L.exists_rowRegularChart k (X (some k)) hρ (by linarith) hcurv hslab hwin hN

/-- **Box #6 over the Nash-entropy transfer alone.** -/
theorem bamStruct_thm_2_5_of_nashTransfer (h : ∀ n [NeZero n], RFLimitNashTransferStatement n) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_children (fun n _ => noncollapsedRFLimitRadiusTransfer_of_nashTransfer (h n))
    (fun n _ => noncollapsedRFLimitNashFloor_of_nashTransfer (h n))

end RicciFlow.Bamler.Structure

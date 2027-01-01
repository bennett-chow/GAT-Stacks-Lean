/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSmoothSetChartDim
import RicciFlow.Bamler.Structure.LimitNashBlowupGaussianAt
import RicciFlow.Bamler.Structure.LimitNashStarExpMoment
import RicciFlow.Bamler.Structure.NashSupportRowIdentityBox210
import RicciFlow.Bamler.Structure.Box210Closed

/-! # The §2.3 Nash-entropy transfer over the per-limit small-scale statement

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_NN_in_limit` (a), (c)
(l.5245–5302), in the setting of Subsection 2.3 (l.666–671).

`rfLimitNashTransfer_of_children` (`RFLimitNashTransfer.lean`) takes the GLOBAL
`LimitNashSmallScaleRegularStatement n`. Here that statement is derived from the per-limit
`LimitNashSmallScaleRegularAtStatement n` and `Box210NullEveryStatement`: the conclusion of
`Box210NullEveryStatement` at a limit `L` is, binder for binder, `NoncollapsedRFLimitNullAt L`
(`noncollapsedRFLimitNullAt_of_nullEvery`).

* `rfLimitNashTransfer_of_null_smallAt`: over `Box210NullEveryStatement` and the per-limit
  small-scale statement (`Box210RowNash`, `Box210IntrinsicConvergence` are the proved
  `box210RowNash`, `box210IntrinsicConvergence`).
* `limitNashSmallScaleRegularAt_of_gaussian`: the per-limit small-scale statement over
  `ChartKernelGaussianAsymptoticsStatement` alone (proved per-limit chain; no null hypothesis
  beyond the one of `L` carried by the statement itself).
* `rfLimitNashTransfer_of_null_gaussian`: the transfer over `Box210NullEveryStatement` and
  `ChartKernelGaussianAsymptoticsStatement`.

`Box210NullEveryStatement` appears only as an explicit hypothesis of the two assembly theorems.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **The null condition of every limit gives the null condition of one limit.** -/
theorem noncollapsedRFLimitNullAt_of_nullEvery (hnull : Box210NullEveryStatement)
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) :
    NoncollapsedRFLimitNullAt L :=
  fun hS hIn t x s hs hst => hnull L hS hIn t x s hs hst

/-- **The global small-scale statement from the per-limit one and the null condition.** -/
theorem limitNashSmallScaleRegular_of_null_smallAt (hnull : Box210NullEveryStatement)
    {n : ℕ} [NeZero n] (hsmall : LimitNashSmallScaleRegularAtStatement n) :
    LimitNashSmallScaleRegularStatement n :=
  fun L x hx ε hε δ hδ => hsmall L (noncollapsedRFLimitNullAt_of_nullEvery hnull L) x hx ε hε δ hδ

/-- **The Nash-entropy transfer over the null condition and the per-limit small-scale
statement.** -/
theorem rfLimitNashTransfer_of_null_smallAt (hnull : Box210NullEveryStatement)
    (hsmall : ∀ n [NeZero n], LimitNashSmallScaleRegularAtStatement n) :
    ∀ n [NeZero n], RFLimitNashTransferStatement n := fun n _ =>
  rfLimitNashTransfer_of_children box210RowNash box210IntrinsicConvergence hnull
    (limitNashSmallScaleRegular_of_null_smallAt hnull (hsmall n))

/-- **The per-limit small-scale Nash entropy over the chart-kernel Gaussian asymptotics**
(the proved per-limit chain: star floor, star exponential moment, chart dimension under the
null condition of `L`, blow-up, centre ball, local Gaussian). -/
theorem limitNashSmallScaleRegularAt_of_gaussian (hK : ChartKernelGaussianAsymptoticsStatement)
    (n : ℕ) [NeZero n] : LimitNashSmallScaleRegularAtStatement n :=
  limitNashSmallScaleRegularAt_of_children
    (limitNashKernelFloorAt_of_children box210Setting (limitNashStarFloor n)
      (limitNashStarExpMoment n))
    (limitNashLocalGaussianAt_of_child
      (limitNashCenterBallGaussianAt_of_child (limitNashBlowupGaussianAt_of_child hK)))
    (noncollapsedRFLimitRegularDimensionAt_of_child noncollapsedRFLimitSmoothSetChartDim)

/-- **The Nash-entropy transfer over the null condition and the chart-kernel Gaussian
asymptotics.** -/
theorem rfLimitNashTransfer_of_null_gaussian (hnull : Box210NullEveryStatement)
    (hK : ChartKernelGaussianAsymptoticsStatement) :
    ∀ n [NeZero n], RFLimitNashTransferStatement n :=
  rfLimitNashTransfer_of_null_smallAt hnull fun n _ => limitNashSmallScaleRegularAt_of_gaussian hK n

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RFLimitNashTransferAt

/-! # The non-per-limit Nash Gaussian children over the null condition

Bamler III, arXiv:2009.03243v2, proof of `Thm_NN_in_limit` (c), l.5317–5325.

The unprimed `LimitNashCenterBallGaussianStatement n` (`LimitNashLocalGaussian.lean`) has no
dimension hypothesis: `RegularChart.dim` is a free field, and the statement's `n/2` matches the
chart dimension only when the charts of `L` are `n`-dimensional. That holds for every `L` under
its own null condition (`noncollapsedRFLimitRegularDimensionAt_of_child`), so with
`Box210NullEveryStatement` as an explicit hypothesis the unprimed statement follows from the
per-limit one. Likewise for `LimitNashLocalGaussianStatement` and
`LimitNashSmallScaleRegularStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Every limit has `n`-dimensional regular charts, under the null condition of every
limit.** -/
theorem noncollapsedRFLimitRegularDim_of_nullEvery (hnull : Box210NullEveryStatement)
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) :
    NoncollapsedRFLimitRegularDim L :=
  noncollapsedRFLimitRegularDimensionAt_of_child noncollapsedRFLimitSmoothSetChartDim L
    (noncollapsedRFLimitNullAt_of_nullEvery hnull L)

/-- **The unprimed centre-ball Gaussian from the per-limit one and the null condition.** -/
theorem limitNashCenterBallGaussian_of_null_at (hnull : Box210NullEveryStatement)
    {n : ℕ} [NeZero n] (hball : LimitNashCenterBallGaussianAtStatement n) :
    LimitNashCenterBallGaussianStatement n :=
  fun L x hx η hη => hball L (noncollapsedRFLimitRegularDim_of_nullEvery hnull L) x hx η hη

/-- **The unprimed centre-ball Gaussian over the null condition and the chart-kernel Gaussian
asymptotics.** -/
theorem limitNashCenterBallGaussian_of_null_gaussian (hnull : Box210NullEveryStatement)
    (hK : ChartKernelGaussianAsymptoticsStatement) (n : ℕ) [NeZero n] :
    LimitNashCenterBallGaussianStatement n :=
  limitNashCenterBallGaussian_of_null_at hnull
    (limitNashCenterBallGaussianAt_of_child (limitNashBlowupGaussianAt_of_child hK))

/-- **The unprimed local Gaussian over the null condition and the chart-kernel Gaussian
asymptotics** (through the unprimed glue `limitNashLocalGaussian_of_child`). -/
theorem limitNashLocalGaussian_of_null_gaussian (hnull : Box210NullEveryStatement)
    (hK : ChartKernelGaussianAsymptoticsStatement) (n : ℕ) [NeZero n] :
    LimitNashLocalGaussianStatement n :=
  limitNashLocalGaussian_of_child (limitNashCenterBallGaussian_of_null_gaussian hnull hK n)

/-- **The unprimed small-scale Nash entropy over the null condition and the chart-kernel
Gaussian asymptotics.** -/
theorem limitNashSmallScaleRegular_of_null_gaussian (hnull : Box210NullEveryStatement)
    (hK : ChartKernelGaussianAsymptoticsStatement) (n : ℕ) [NeZero n] :
    LimitNashSmallScaleRegularStatement n :=
  limitNashSmallScaleRegular_of_null_smallAt hnull (limitNashSmallScaleRegularAt_of_gaussian hK n)

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChartRowFatouSplit

/-! # Box 2.18, child (F-m): the row slice integrand is measurable in time, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), first identity of
(2.19), via Theorem 15.69 (`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph
(l.5607–5614). The time Fatou step of `box218ChartRowFatou_of_children` needs the row slice
integrand `t ↦ ∫ 2|t| |Ric + ∇²fᵢ - g/(2|t|)|² dμ_{i,t}` to be a.e.-measurable in time.

`Box218RowSliceDefectMeasurableStatement` (`Box218ChartRowFatouSplit.lean:149`, frozen) is closed
here (`box218RowSliceDefectMeasurable_of_continuousOn`) over one child:

* (F-m-c) `Box218RowSliceDefectContinuousOnStatement`: the row slice integrand is continuous on
  the open row time interval `(-T_i, 0)`.

The glue: the slice integrand vanishes off the open set `(-T_i, 0)` (it is a `dite` with junk `0`),
so it is the indicator of `(-T_i, 0)` applied to itself; a function continuous on a measurable set
is a.e.-measurable for the restricted measure (`ContinuousOn.aemeasurable`), and
`aemeasurable_indicator_iff` passes to any restriction of Lebesgue measure. The intermediate
`aemeasurable_box218RowSliceDefect_of_restrict` takes only a.e.-measurability on `(-T_i, 0)`, for
a later measurability-only route.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## The row time interval is open -/

/-- `(-T, 0)` is open. -/
theorem isOpen_limitTimes_fm (T : ℝ≥0∞) : IsOpen (limitTimes T) :=
  isOpen_Iio.inter (isOpen_Iio.preimage (ENNReal.continuous_ofReal.comp continuous_neg))

/-- `(-T, 0)` is measurable. -/
theorem measurableSet_limitTimes_fm (T : ℝ≥0∞) : MeasurableSet (limitTimes T) :=
  (isOpen_limitTimes_fm T).measurableSet

section Glue

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

/-- The row slice integrand is the indicator of `(-T_i, 0)` applied to itself. -/
theorem box218RowSliceDefect_eq_indicator (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) :
    box218RowSliceDefect L i =
      (limitTimes (L.toSmoothSeq.T i)).indicator (box218RowSliceDefect L i) := by
  funext t
  by_cases ht : t ∈ limitTimes (L.toSmoothSeq.T i)
  · rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht, box218RowSliceDefect, dite_eq_right ht]

/-- **Measurability-only glue.** If the row slice integrand is a.e.-measurable on `(-T_i, 0)`, it
is a.e.-measurable for every restriction of Lebesgue measure. -/
theorem aemeasurable_box218RowSliceDefect_of_restrict (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ)
    (h : AEMeasurable (box218RowSliceDefect L i) (volume.restrict (limitTimes (L.toSmoothSeq.T i))))
    (s : Set ℝ) : AEMeasurable (box218RowSliceDefect L i) (volume.restrict s) := by
  rw [box218RowSliceDefect_eq_indicator]
  refine (aemeasurable_indicator_iff (measurableSet_limitTimes_fm _)).mpr
    (h.mono_measure ?_)
  exact Measure.restrict_mono_measure Measure.restrict_le_self _

end Glue

/-! ## The child -/

/-- **Child (F-m-c): the row slice integrand is continuous on `(-T_i, 0)`.** The function
`t ↦ ∫ 2|t| |Ric_{g_{i,t}} + ∇²fᵢ(·, t) - g_{i,t}/(2|t|)|²_{g_{i,t}} dμ_{i,t}` (values in `[0, ∞]`)
is continuous on the open row time interval.
*Why true:* fix `[a', b'] ⊂ (-T_i, 0)`. The row is a compact manifold `M_i` with a jointly smooth
Ricci flow (`IsRicciFlowOn.metric_local_extension`) and the actual smooth heat kernel `K_i`
(`IsEvolvingHeatKernelOn`). The density `vᵢ(z, t) = ∫ K_i(y, t/2; z, t) dμ_{i,t/2}(y)` of
`μ_{i,t}` against `dg_{i,t}` is the density of a conjugate heat flow (reproduction formula), hence
smooth and positive on `M_i × (-T_i, 0)`, so `fᵢ = -log vᵢ - (n/2) log(4π|t|)` is smooth there.
The Hilbert–Schmidt supremum over `g_{i,t}`-orthonormal frames equals `|A|²_{g_{i,t}}` for
`A = Ric + ∇²fᵢ - g/(2|t|)` (frame independence; frames exist since `n ≥ 1`), a continuous function
on `M_i × [a', b']`. Writing `dμ_{i,t} = vᵢ(·, t) (dg_{i,t}/dg_{i,a'}) dg_{i,a'}`, the integrand
against the fixed measure `dg_{i,a'}` is continuous and bounded on the compact `M_i × [a', b']`,
and dominated convergence gives continuity of the finite integral. *Alternative for the
measures:* the proved `rowShiftMeasureContinuity` (`RowShiftMeasureContinuityProof.lean:107`)
gives `W_1`-continuity of `t ↦ μ_{i,t}` read in a fixed slice, uniformly on windows; on the compact
`M_i` this is weak convergence, and with `F(t, ·)` uniformly continuous on `M_i × [a', b']`,
`|∫ F(t) dμ_t - ∫ F(s) dμ_s| ≤ sup |F(t) - F(s)| + |∫ F(s) d(μ_t - μ_s)| → 0`.
*Model:* static flat torus of volume `V`, `μ` uniform: `n/(2|t|)` on `(-T_i, 0)`.
*Size:* 150–250 lines (split next: (c1) joint continuity of the reproduction density `vᵢ` and of
`∇²fᵢ`; (c2) `|A|²` as the frame supremum; (c3) the slice measures, as continuous densities
against a fixed volume or through `rowShiftMeasureContinuity`; (c4) the limit passage). -/
def Box218RowSliceDefectContinuousOnStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ), ContinuousOn (box218RowSliceDefect L i) (limitTimes (L.toSmoothSeq.T i))

/-! ## (F-m) over the child -/

/-- **(F-m) `Box218RowSliceDefectMeasurableStatement`** over (F-m-c). -/
theorem box218RowSliceDefectMeasurable_of_continuousOn
    (hC : Box218RowSliceDefectContinuousOnStatement) :
    Box218RowSliceDefectMeasurableStatement := by
  intro n _ Y₀ τ₀ Tinf L i b c _ _
  exact aemeasurable_box218RowSliceDefect_of_restrict L i
    ((hC L i).aemeasurable (measurableSet_limitTimes_fm _)) _

/-- **(Ae-1)** over (A1-row-W), (A1-lim), (F-a) and (F-m-c). -/
theorem box218LimitPerelmanDefectBound_of_fatouLeaves_continuousOn
    (hW : Box218RowWEntropyStatement) (hN : Box218RowNashTendstoStatement)
    (hF : Box218ChartRowPullbackStatement) (hC : Box218RowSliceDefectContinuousOnStatement) :
    Box218LimitPerelmanDefectBoundStatement :=
  box218LimitPerelmanDefectBound_of_fatouLeaves hW hN hF
    (box218RowSliceDefectMeasurable_of_continuousOn hC)

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RowSliceDefectMeasurableProof

/-! # Box 2.18, child (F-m) by a measurability-only route, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), first identity of
(2.19), via Theorem 15.69 (`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph
(l.5607–5614). The time Fatou step needs the row slice integrand
`t ↦ ∫ 2|t| |Ric + ∇²fᵢ - g/(2|t|)|² dμ_{i,t}` to be a.e.-measurable in time.

`Box218RowSliceDefectMeasurableStatement` (`Box218ChartRowFatouSplit.lean:149`, frozen) is closed
here (`box218RowSliceDefectMeasurable_of_densityChildren`) without the continuity child (F-m-c),
over two measurability children:

* (F-m-ρ) `Box218RowSliceMeasureDensityStatement`: below each fixed `s < 0`, the slice measures
  `μ_{i,t}` have densities `w(t, ·)` against one fixed finite measure `ν` on `M_i`, with `w`
  jointly measurable on `ℝ × M_i` (reproduction from the time `s`).
* (F-m-D) `Box218RowSolitonDefectJointMeasurableStatement`: the squared soliton defect, cut off to
  the slab `(-T_i, 0) × M_i`, is jointly measurable on `ℝ × M_i`.

The glue: on `(-T_i, 0)` the slice integral is `∫ w(t, p) · 2|t| · D(t, p) dν(p)`
(`lintegral_withDensity_eq_lintegral_mul`), which is measurable in `t` by Tonelli
(`Measurable.lintegral_prod_right'`), below each fixed `s < 0`; `(-T_i, 0)` is the countable
union of these windows (`aemeasurable_iUnion_iff`), and J480's
`aemeasurable_box218RowSliceDefect_of_restrict` passes to every window `(-c, -b)`.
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

/-! ## The children -/

/-- **Child (F-m-ρ): below any fixed time, the slice measures have jointly measurable densities
against a fixed finite measure.** On row `i`, for every `s < 0` there are a finite measure `ν` on
`M_i` and a measurable `w : ℝ × M_i → [0, ∞]` with `μ_{i,t} = w(t, ·) ν` for every
`t ∈ (-T_i, 0)` with `t < s`.
*Why true:* vacuous unless `s ∈ (-T_i, 0)`. Then reproduction from `s`
(`(S.μ i).reproduction`, `metricFlowOfRicciFlowOn_kernel`, `conjugateKernelMeasure_of_lt`) gives
`μ_{i,t} = ∫ K_i(y, s; ·, t) dg_{i,t} dμ_{i,s}(y) = vₛ(·, t) dg_{i,t}` with
`vₛ(z, t) = ∫ K_i(y, s; z, t) dμ_{i,s}(y)` (Tonelli; `K_i` is jointly continuous on the slab).
Take `ν = dg_{i,t₀}` for one `t₀ ∈ (-T_i, 0)` (finite: `M_i` is compact) and
`dg_{i,t} = ρ(t, ·) dg_{i,t₀}` with `ρ` the jointly continuous volume density of the smooth flow
(`riemannianVolumeDensity_family_continuousOn`, `riemannianVolumeMeasure_eq_withDensity`). Put
`w = vₛ ρ` on `(-T_i, s) × M_i` and `0` off it: measurable by Tonelli and continuity.
*Model:* static flat torus of volume `V`, `μ` uniform: `ν = dg`, `w = 1/V` on the slab.
*Size:* 120–180 lines (the reproduction density as a `withDensity`; its joint measurability). -/
def Box218RowSliceMeasureDensityStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ)
    (s : ℝ), s < 0 →
    ∃ (ν : Measure (L.toSmoothSeq.M i)) (w : ℝ × L.toSmoothSeq.M i → ℝ≥0∞),
      IsFiniteMeasure ν ∧ Measurable w ∧
      ∀ (t : ℝ) (ht : t ∈ limitTimes (L.toSmoothSeq.T i)), t < s →
        ((L.toSmoothSeq.μ i).probability ⟨t, ht⟩ :
            Measure ((L.toSmoothSeq.rowFlow i).Slice ⟨t, ht⟩)) =
          ν.withDensity (fun p => w (t, p))

/-- **Child (F-m-D): the soliton defect is jointly measurable on the slab.** The function
`(t, p) ↦ |Ric + ∇²fᵢ - g/(2|t|)|²_{g_{i,t}}(p)` on `(-T_i, 0) × M_i`, extended by `0`, is
measurable on `ℝ × M_i`.
*Why true:* for `t ∈ (-T_i, 0)` also `t/2 ∈ (-T_i, 0)`, so `fᵢ = -log vᵢ - (n/2) log(4π|t|)` with
`vᵢ` the positive smooth reproduction density; the metrics are jointly smooth
(`IsRicciFlowOn.metric_local_extension`), so `Ric`, `∇²fᵢ`, `g` are jointly continuous in charts.
The frame supremum equals `|A|²_{g_{i,t}}` (Hilbert–Schmidt norms do not depend on the
orthonormal frame; frames exist), a continuous function on the open slab; extended by `0` it is
measurable (`ℝ × M_i` is second countable, so its Borel and product σ-algebras agree).
*Model:* static flat torus: `n/(4t²)` on the slab.
*Size:* 150–220 lines (frame supremum `= |A|²`; joint continuity of `∇²fᵢ`). -/
def Box218RowSolitonDefectJointMeasurableStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ),
    Measurable ((limitTimes (L.toSmoothSeq.T i) ×ˢ (univ : Set (L.toSmoothSeq.M i))).indicator
      (fun q : ℝ × L.toSmoothSeq.M i => box218RowSolitonDefect L i q.1 q.2))

/-! ## The glue -/

section Glue

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

/-- **Below a fixed time, the row slice integrand agrees with a measurable function**, over
(F-m-ρ) and (F-m-D): `t ↦ ∫ w(t, p) · 2|t| · D(t, p) dν(p)` (Tonelli). -/
theorem exists_measurable_eq_box218RowSliceDefect_of_densityChildren
    (hρ : Box218RowSliceMeasureDensityStatement)
    (hD : Box218RowSolitonDefectJointMeasurableStatement)
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) {s : ℝ} (hs : s < 0) :
    ∃ Φ : ℝ → ℝ≥0∞, Measurable Φ ∧
      ∀ t ∈ limitTimes (L.toSmoothSeq.T i), t < s → box218RowSliceDefect L i t = Φ t := by
  obtain ⟨ν, w, hν, hw, hμ⟩ := hρ L i s hs
  set U := limitTimes (L.toSmoothSeq.T i) with hU
  set D : ℝ × L.toSmoothSeq.M i → ℝ≥0∞ :=
    (U ×ˢ (univ : Set (L.toSmoothSeq.M i))).indicator
      (fun q : ℝ × L.toSmoothSeq.M i => box218RowSolitonDefect L i q.1 q.2) with hDdef
  have hDm : Measurable D := hD L i
  set H : ℝ × L.toSmoothSeq.M i → ℝ≥0∞ :=
    fun q => w q * (ENNReal.ofReal (2 * |q.1|) * D q) with hHdef
  have hH : Measurable H :=
    hw.mul ((ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst.abs)).mul hDm)
  refine ⟨fun t => ∫⁻ p, H (t, p) ∂ν, hH.lintegral_prod_right', fun t ht hts => ?_⟩
  rw [box218RowSliceDefect, dite_eq_left ht, hμ t ht hts]
  calc _ = ∫⁻ p, ENNReal.ofReal (2 * |t|) * D (t, p)
          ∂(ν.withDensity fun p => w (t, p)) := by
        refine lintegral_congr fun p => ?_
        have hp : ((t, p) : ℝ × L.toSmoothSeq.M i) ∈ U ×ˢ (univ : Set (L.toSmoothSeq.M i)) :=
          ⟨ht, trivial⟩
        exact congrArg (ENNReal.ofReal (2 * |t|) * ·) (indicator_of_mem hp
          (fun q : ℝ × L.toSmoothSeq.M i => box218RowSolitonDefect L i q.1 q.2)).symm
    _ = ∫⁻ p, H (t, p) ∂ν :=
        lintegral_withDensity_eq_lintegral_mul _ (hw.comp measurable_prodMk_left)
          (measurable_const.mul (hDm.comp measurable_prodMk_left))

/-- `(-T, 0)` is the increasing union of the `(-T, 0) ∩ (-∞, -1/(k+1))`. -/
theorem limitTimes_eq_iUnion_Iio (T : ℝ≥0∞) :
    limitTimes T = ⋃ k : ℕ, limitTimes T ∩ Iio (-(1 / ((k : ℝ) + 1))) := by
  ext t
  simp only [mem_iUnion, mem_inter_iff, mem_Iio]
  constructor
  · intro ht
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr ht.1)
    exact ⟨k, ht, by linarith⟩
  · rintro ⟨k, ht, -⟩
    exact ht

/-- **The row slice integrand is a.e.-measurable on `(-T_i, 0)`** over (F-m-ρ) and (F-m-D). -/
theorem aemeasurable_box218RowSliceDefect_of_densityChildren
    (hρ : Box218RowSliceMeasureDensityStatement)
    (hD : Box218RowSolitonDefectJointMeasurableStatement)
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) :
    AEMeasurable (box218RowSliceDefect L i)
      (volume.restrict (limitTimes (L.toSmoothSeq.T i))) := by
  rw [limitTimes_eq_iUnion_Iio, aemeasurable_iUnion_iff]
  intro k
  have hk : -(1 / ((k : ℝ) + 1)) < 0 := neg_lt_zero.mpr (by positivity)
  obtain ⟨Φ, hΦ, hEq⟩ := exists_measurable_eq_box218RowSliceDefect_of_densityChildren hρ hD L i hk
  refine hΦ.aemeasurable.congr ?_
  refine (ae_restrict_iff' ((measurableSet_limitTimes_fm _).inter measurableSet_Iio)).mpr
    (Eventually.of_forall fun t ht => (hEq t ht.1 ht.2).symm)

/-- **(F-m) `Box218RowSliceDefectMeasurableStatement`** over (F-m-ρ) and (F-m-D), bypassing the
continuity child (F-m-c). -/
theorem box218RowSliceDefectMeasurable_of_densityChildren
    (hρ : Box218RowSliceMeasureDensityStatement)
    (hD : Box218RowSolitonDefectJointMeasurableStatement) :
    Box218RowSliceDefectMeasurableStatement := by
  intro n _ Y₀ τ₀ Tinf L i b c _ _
  exact aemeasurable_box218RowSliceDefect_of_restrict L i
    (aemeasurable_box218RowSliceDefect_of_densityChildren hρ hD L i) _

end Glue

/-- **(Ae-1)** over (A1-row-W), (A1-lim), (F-a), (F-m-ρ) and (F-m-D). -/
theorem box218LimitPerelmanDefectBound_of_fatouLeaves_density
    (hW : Box218RowWEntropyStatement) (hN : Box218RowNashTendstoStatement)
    (hF : Box218ChartRowPullbackStatement) (hρ : Box218RowSliceMeasureDensityStatement)
    (hD : Box218RowSolitonDefectJointMeasurableStatement) :
    Box218LimitPerelmanDefectBoundStatement :=
  box218LimitPerelmanDefectBound_of_fatouLeaves hW hN hF
    (box218RowSliceDefectMeasurable_of_densityChildren hρ hD)

end RicciFlow.Bamler.Structure

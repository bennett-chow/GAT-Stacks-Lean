/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChartScalarLowerSplit
import RicciFlow.Bamler.Structure.Box218ScalarScaledTransferSplit
import RicciFlow.Bamler.Structure.ConvergenceChartScalarProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
import RicciFlow.Checks.ClaudeC.NoncollapsedRFLimitStatements001
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Bamler.MetricFlow.OriginalRegularChart
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Box 2.18, `hnonneg` child 2, (L2): the chart scalar capture, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 2.18, l.7655, with
Theorem 2.5 (`Thm_R_RR_star_intro`, l.534; in the setting of Subsection 2.3 by Theorem 2.14) and
Bamler II, arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`,
journal 9.21) in the atlas form `thm921_atlas_of_setting_isOpen`.

`Box218ChartScalarCaptureStatement` (`Box218ChartScalarLowerSplit.lean`, frozen) is closed over
three children:

* (C-a) `Box218ChartConvergenceChartStatement`: every point `φ(p, s)` of a regular chart of
  `𝒳_{<0}` is `K.lim(z, s)` for an atlas member `K` of Theorem 9.21 along a subsequence, with
  `s` interior to the chart times of `K.lim`. **Proved** over Theorem 2.5
  (`BamStructBoxes.bamStruct_thm_2_5_Statement`, ConeALE input #3, `ℛ ⊆ ℛ*`) by
  `box218ChartConvergenceChart_of_thm25`, from the proved atlas `thm921_atlas_of_setting_isOpen`
  (the limit times `(-T_∞, 0)` have no top, so `ℛ*_{<top} = ℛ*`);
* (C-b) `Box218LimitChartScalarAgreeStatement`: two regular charts of `𝒳_{<0}` through the same
  space-time point have the same scalar curvature there. **Proved** (`box218LimitChartScalarAgree`)
  from the generic `box218_regularChart_metricScalarAt_eq` (slice transitions are smooth
  isometries, `RegularChart.exists_sliceTransition_isometry`);
* (C-c) `Box218RowChartScalarStatement`: the scalar curvature of a regular chart of a row flow is a
  scalar curvature of the row metric `g_{i,t}` at the same time. **Proved**
  (`box218RowChartScalar`) by comparison with the identity chart of the row.

The glue `box218ChartScalarCapture_of_children` reads the stage scalar curvatures of `K` at
`toCarrier k z` (proved convergence `convergenceChartScalar`, the generic `C²` chart passage) and
transports both ends with (C-b) and (C-c). Hence `box218ChartScalarCapture_of_thm25`: (L2) over
Theorem 2.5 alone, and `box218ScalarNonneg_of_scaledTransfer_thm25`: `R_X ≥ 0` over the scaled
transfer and Theorem 2.5; `box218ScalarNonneg_of_thm25`: the same with child 1 the proved
`box218ScalarScaledTransfer`, so `hnonneg` rests on Theorem 2.5 alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal
universe u

namespace RicciFlow.Bamler.Structure

/-! ## The children -/

/-- **Child (C-a): an atlas member of Theorem 9.21 through every regular chart point.** For every
regular chart `φ` of `𝒳_{<0}`, chart time `s` and point `p`, there are a subsequence `σ`, an atlas
member `K` of Theorem 9.21 along `σ` (retained set `∅`), a point `z` of its limit chart with
`s ∈ int K.lim.times` and `K.lim(z, s) = φ(p, s)`.
*Source:* Bamler III Theorem 2.5 (`ℛ = ℛ*`, l.534) and Bamler II Theorem 9.31 (atlas form).
*Why true:* `φ(p, s) ∈ ℛ ⊆ ℛ*` (Theorem 2.5) and the atlas of `thm921_atlas_of_setting_isOpen`
covers `ℛ*` (no top time) with open chart times. *Status:* proved over Theorem 2.5 below. -/
def Box218ChartConvergenceChartStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, ∀ (s : φ.times) (p : φ.Carrier),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∃ K : ConvergenceChart (fun o => L.pairs (o.map σ)) (L.C.reindex (Option.map σ))
            (∅ : Set ℝ),
          ∃ (z : K.lim.Carrier) (hs : (s : ℝ) ∈ K.lim.times), (s : ℝ) ∈ interior K.lim.times ∧
            (K.lim.toSpaceTime (z, ⟨s, hs⟩) : L.flow.SpaceTime) =
              (φ.toFun (p, s) : L.flow.SpaceTime)

/-- **Child (C-b): regular charts through one point agree on the scalar curvature.** If a regular
chart `c` of `𝒳_{<0}` and a chart `φ` of the regular part `ℛ` meet at time `s`,
`c(z, s) = φ(p, s)`, then `R_{c.metric s}(z) = R_{φ.metric s}(p)`.
*Source:* Bamler II, Theorem 9.12(a) and Claim 9.12.1 (Myers–Steenrod).
*Why true:* `φ = c'.toRegularPartChart` for a regular chart `c'` (the atlas of
`IsHConcentrated.regularPartSpacetime` is `range toRegularPartChart`, by `rfl`), and the regular
charts are compatible (`NoncollapsedRFLimit.pairs_regularPartsCompatible`): near `z` the slice
transition from `c` to `c'` at time `s` is a smooth isometry of `c.metric s` onto `c'.metric s`
(as in `RegularChart.exists_sliceTransition_isometry`), so `c.metric s` is the local pull-back of
`c'.metric s` and `metricScalarAt_localPull` applies.
*Size:* 80-150 lines. -/
def Box218LimitChartScalarAgreeStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, ∀ (s : φ.times) (p : φ.Carrier)
      (c : L.flow.RegularChart) (z : c.Carrier) (hs : (s : ℝ) ∈ c.times),
      (c.toSpaceTime (z, ⟨s, hs⟩) : L.flow.SpaceTime) = (φ.toFun (p, s) : L.flow.SpaceTime) →
        metricScalarAt (c.metric s) z = metricScalarAt (φ.metric s) p

/-- **Child (C-c): row regular charts read the row scalar curvature.** For a regular chart `c` of
the `i`-th row flow (the support pair of `μ_i` over `metricFlowOfRicciFlowOn`), a chart time `t`
and a point `y`, `R_{c.metric t}(y) = R_{g_{i,t}}(x)` for some `x ∈ M_i` (namely the point of
`M_i` under `c_t(y)`).
*Source:* Bamler II, Definition 9.1/9.12 (regular charts), Myers–Steenrod.
*Why true:* the row slices are the full Riemannian slices `(M_i, d_{g_{i,t}})`
(`NoncollapsedRFLimit.row_support_eq_univ`); the slice map `c_t` is a local metric isometry from
`(c.Carrier, d_{c.metric t})` into `(M_i, d_{g_{i,t}})`, hence (Myers–Steenrod) a smooth local
Riemannian isometry, so `c.metric t` is the local pull-back of `g_{i,t}` and
`metricScalarAt_localPull` applies (as in `LimitRow.metricScalarAt_windowRegularChart_slice`).
*Size:* 100-200 lines. -/
def Box218RowChartScalarStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ)
    (c : (L.pairs (some i)).flow.RegularChart) (t : ℝ) (_ht : t ∈ c.times) (y : c.Carrier),
      ∃ x : L.toSmoothSeq.M i, metricScalarAt (c.metric t) y = metricScalarAt (L.g i t) x

/-! ## (C-b) and (C-c), proved -/

/-- **Regular charts through one point agree on the scalar curvature** (any metric flow): if
`c(z, t) = c'(p, t)`, then `R_{c.metric t}(z) = R_{c'.metric t}(p)`. The slice transition `χ` from
`c` to `c'` at time `t` is a smooth isometry near `z`
(`RegularChart.exists_sliceTransition_isometry`, local Myers–Steenrod), agreeing with a partial
diffeomorphism `Φ` on its source, so `metricScalarAt_eq_of_partialDiffeomorph_inner` applies on
`Φ.source ∩ U`. -/
theorem box218_regularChart_metricScalarAt_eq {I : Set ℝ} {F : MetricFlow.{u} I}
    (c c' : F.RegularChart) {t : ℝ} (ht : t ∈ c.times) (ht' : t ∈ c'.times) {z : c.Carrier}
    {p : c'.Carrier} (hyz : c.toSpaceTime (z, ⟨t, ht⟩) = c'.toSpaceTime (p, ⟨t, ht'⟩)) :
    metricScalarAt (c.metric t) z = metricScalarAt (c'.metric t) p := by
  obtain ⟨-, χ, U, hU, hzU, hχz, -, hχ, hiso⟩ :=
    RegularChart.exists_sliceTransition_isometry c c' ht ht' hyz
  obtain ⟨Φ, hzΦ, hEq⟩ := hχ ⟨z, hzU⟩
  let W : TopologicalSpace.Opens c.Carrier := ⟨Φ.source ∩ U, Φ.open_source.inter hU⟩
  have hinner : ∀ y ∈ W, ∀ v w : TangentSpace (𝓡 c.dim) y,
      (c.metric t).inner y v w = (c'.metric t).inner (Φ y)
        (mfderiv (𝓡 c.dim) (𝓡 c'.dim) Φ y v) (mfderiv (𝓡 c.dim) (𝓡 c'.dim) Φ y w) := by
    intro y hy v w
    have hy' : y ∈ Φ.source ∩ U := hy
    have hmf : mfderiv (𝓡 c.dim) (𝓡 c'.dim) χ y = mfderiv (𝓡 c.dim) (𝓡 c'.dim) Φ y :=
      (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hy'.1) hEq).mfderiv_eq
    have hχy : χ y = Φ y := hEq hy'.1
    have h := hiso y hy'.2 v w
    rw [hmf, hχy] at h
    exact h.symm
  have h := metricScalarAt_eq_of_partialDiffeomorph_inner (c.metric t) (c'.metric t) Φ W
    inter_subset_left hinner (x := z) ⟨hzΦ, hzU⟩
  have hΦz : Φ z = p := (hEq hzΦ).symm.trans hχz
  rw [h, hΦz]

/-- **(C-b), proved**: `φ = c'.toRegularPartChart` (the atlas of
`IsHConcentrated.regularPartSpacetime` is `range toRegularPartChart`), then
`box218_regularChart_metricScalarAt_eq`. -/
theorem box218LimitChartScalarAgree : Box218LimitChartScalarAgreeStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ s p c z hs hpt
  have hφ' : φ ∈ range (RegularChart.toRegularPartChart (F := L.flow)) := hφ
  obtain ⟨c', rfl⟩ := hφ'
  exact box218_regularChart_metricScalarAt_eq c c' hs (c'.openTimes_subset s.2) hpt

/-- **(C-c), proved**: compare `c` with the global identity chart `ψ` of the row (the identity
regular chart `regularChartOfRicciFlowOn` of `(M_i, g_i)`, carried to the support pair by
`ofConjugateHeatFlowSupportFlowIsometry`, as in `NoncollapsedRFLimit.exists_rowRegularChart`):
`c(y, t) = ψ(x, t)` with `x` the point of `M_i` under `c(y, t)`, and `ψ.metric = g_i`. -/
theorem box218RowChartScalar : Box218RowChartScalarStatement := by
  intro n _ Y₀ τ₀ Tinf L i c t ht y
  let iso : FlowIsometry (L.toSmoothSeq.rowFlow i) (L.pairs (some i)).flow :=
    (ofConjugateHeatFlowSupportFlowIsometry (L.toSmoothSeq.μ i) subset_rfl
      fun t => L.row_support_eq_univ i ⟨t, t.2⟩).symm
  let ψ : (L.pairs (some i)).flow.RegularChart :=
    (regularChartOfRicciFlowOn (limitTimes_ordConnected _) (limitTimes_leftOpen _)
      (L.toSmoothSeq.isRicciFlowOn i) (L.toSmoothSeq.isKernel i)).mapFlowIsometry iso
  have htψ : t ∈ ψ.times := c.times_subset ht
  let x : L.toSmoothSeq.M i := (c.toSpaceTime (y, ⟨t, ht⟩)).point.val
  have hw : c.toSpaceTime (y, ⟨t, ht⟩) = ψ.toSpaceTime (x, ⟨t, htψ⟩) := rfl
  exact ⟨x, box218_regularChart_metricScalarAt_eq c ψ ht htψ hw⟩

/-! ## (C-a) over Theorem 2.5 -/

/-- **(C-a) over Theorem 2.5** (ConeALE input #3, `bamStruct_thm_2_5_Statement`): the point
`φ(p, s)` is regular, hence in `ℛ*`; the open atlas of Theorem 9.21 along `id ∘ ns` covers it. -/
theorem box218ChartConvergenceChart_of_thm25
    (h25 : BamStructBoxes.bamStruct_thm_2_5_Statement) :
    Box218ChartConvergenceChartStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ s p
  have hS := L.toSetting (empty_subset L.J)
  have hI : ∀ o, (L.pairs o).times.OrdConnected := L.pairs_ordConnected
  have hIn : ∀ o, (L.pairs o).times.Nontrivial := L.pairs_nontrivial
  have hcompat := L.pairs_regularPartsCompatible
  obtain ⟨ns, hns, ι, -, K, hU, -, -, -, -, hopen⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hcompat id strictMono_id
  set x : L.flow.SpaceTime := (φ.toFun (p, s) : L.flow.SpaceTime) with hxdef
  have hxR : x ∈ L.flow.regularPart := (φ.toFun (p, s)).2
  have hxs : (x.time : ℝ) = s := φ.time_toFun (p, s)
  have hx25 := h25 L hI hIn hcompat x hxR
  have hxlt : ∃ t ∈ limitTimes Tinf, (x.time : ℝ) < t :=
    limitTimes_exists_gt (L.limit.subset x.time.2)
  have hxU : x ∈ ⋃ α, range (K α).lim.toSpaceTime := by
    rw [hU]
    exact ⟨hx25, hxlt⟩
  obtain ⟨α, ⟨z, ⟨t, ht⟩⟩, hzt⟩ := mem_iUnion.1 hxU
  have hts : t = s := (congrArg (fun y : L.flow.SpaceTime => (y.time : ℝ)) hzt).trans hxs
  subst hts
  refine ⟨id ∘ ns, strictMono_id.comp hns, K α, z, ht, ?_, hzt⟩
  rw [(hopen α).interior_eq]
  exact ht

/-! ## The glue -/

/-- **`Box218ChartScalarCaptureStatement` over (C-a), (C-b) and (C-c).** Along the subsequence of
(C-a), the stage scalar curvatures at `K.toCarrier k z`, time `s`, converge to `R_{K.lim}(z, s)`
(`convergenceChartScalar` along the constant sequence `(z, s)`); (C-c) reads them as row scalar
curvatures `R_{g_{σ k, s}}(xₖ)` (eventually `s` is a stage chart time), and (C-b) identifies the
limit with `R_{φ.metric s}(p)`. -/
theorem box218ChartScalarCapture_of_children (ha : Box218ChartConvergenceChartStatement)
    (hb : Box218LimitChartScalarAgreeStatement) (hc : Box218RowChartScalarStatement) :
    Box218ChartScalarCaptureStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ _hd s p
  obtain ⟨σ, hσ, K, z, hs, hint, hpt⟩ := ha L φ hφ s p
  have hlim := convergenceChartScalar K z hint (fun _ => (z, (s : ℝ))) tendsto_const_nhds
  have hx : ∀ k, ∃ x : L.toSmoothSeq.M (σ k), (s : ℝ) ∈ (K.chart k).times →
      metricScalarAt ((K.chart k).metric s) (K.toCarrier k z) =
        metricScalarAt (L.g (σ k) s) x := by
    intro k
    by_cases h : (s : ℝ) ∈ (K.chart k).times
    · obtain ⟨x, hx⟩ := hc L (σ k) (K.chart k) s h (K.toCarrier k z)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary _, fun h' => absurd h' h⟩
  choose x hx using hx
  refine ⟨σ, hσ, x, ?_⟩
  rw [← hb L φ hφ s p K.lim z hs hpt]
  refine hlim.congr' ?_
  filter_upwards [K.eventually_embedding] with k hk
  exact hx k (hk.1 hs)

/-- **(L2) `Box218ChartScalarCaptureStatement` over Theorem 2.5 alone** (ConeALE input #3,
`bamStruct_thm_2_5_Statement`); (C-b) and (C-c) are proved. -/
theorem box218ChartScalarCapture_of_thm25
    (h25 : BamStructBoxes.bamStruct_thm_2_5_Statement) :
    Box218ChartScalarCaptureStatement :=
  box218ChartScalarCapture_of_children (box218ChartConvergenceChart_of_thm25 h25)
    box218LimitChartScalarAgree box218RowChartScalar

/-- **`Box218ScalarNonnegStatement` (`R_X ≥ 0`, l.7655) over the scaled transfer (child 1),
Theorem 2.5.** -/
theorem box218ScalarNonneg_of_scaledTransfer_thm25
    (htr : Box218ScalarScaledTransferStatement)
    (h25 : BamStructBoxes.bamStruct_thm_2_5_Statement) :
    Box218ScalarNonnegStatement :=
  box218ScalarNonneg_of_scaledTransfer_capture htr (box218ChartScalarCapture_of_thm25 h25)

/-- **`Box218ScalarNonnegStatement` (`R_X ≥ 0`, l.7655) over Theorem 2.5 alone**: child 1 is the
proved `box218ScalarScaledTransfer`. -/
theorem box218ScalarNonneg_of_thm25 (h25 : BamStructBoxes.bamStruct_thm_2_5_Statement) :
    Box218ScalarNonnegStatement :=
  box218ScalarNonneg_of_scaledTransfer_thm25 box218ScalarScaledTransfer h25

end RicciFlow.Bamler.Structure

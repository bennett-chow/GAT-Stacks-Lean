/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LimitHeatEquationDProof
import RicciFlow.Bamler.Structure.LimitRowThm1550SliceBoundsSplit
import RicciFlow.Bamler.Structure.ParamGradNormSqContinuousProof
import RicciFlow.Bamler.Structure.Thm1550SliceGreenChartProof
import RicciFlow.Bamler.Structure.BasePastRepointedIsoProof
import RicciFlow.Bamler.Structure.CentredPastBaseChangeTransportGenProof
import RicciFlow.Bamler.Structure.CentredRegularRicciTransportProof
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart

/-! # (b-lines-Gen), (L-c), (L-t) unconditional; α2a′-Gen and `CurvatureDecayGenLeaves` (J316)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (TeX 5331–5434) and the
proof of `Lem_improve_rrm_10` (TeX 7101–7146). Glue only: (Lc-1a)
`limitRowThm1550ChartC0Bounds`, (Lc-1c) `limitRowThm1550ChartParabolic`, (Lc-1d)
`limitRowThm1550SliceBounds`, (Lc-2) `limitRowThm1550Extraction`, (L-t1) over (Lc-1d),
(L-h1) `unitGradientHessianDimOne`, (P1) `paramGradNormSqContinuous`, (8a)/(8b-1) and child 5
`basePastRepointedIso` are proved.

* (Lc-1), (L-c) `compact`, (L-t1), (L-t) `timeInv`, (b-lines-Gen), (b-lines) at `n = 4`:
  UNCONDITIONAL.
* α2a′-Gen over (8b-2), ValIsoGen, BasePastRegularIff, ShiftTransportPoint.
* `CurvatureDecayGenLeaves` over `baseChange`, `greenZero` and the five α3 leaves.

## Part 2: child 4 `BasePastRegularIffStatement` over three generic children

`ι = BasePast.sliceIso` is the time relabelling, the unit rescaling `R ↦ R^{1, -t(x)}`, the
restriction to `(-∞, 0]` and the support re-wrap. Regularity (Bamler II Definition 9.11) passes
through each stage at a time `t' < 0`:

* (RI-1) `SupportPairRegularIffStatement`: the support pair of a conjugate heat flow with full
  support before `0`; proved (restrict both flows to `(-∞, 0)`, where the support inclusion is a
  flow isometry, `ofConjugateHeatFlowSupportFlowIsometry`, `FlowIsometry.isRegularPoint_iff`);
* (RI-2) `RestrictIicRegularIffStatement`: restriction to `(-∞, 0]` at `t' < 0`; proved
  (both sides restrict to the open window `(-∞, 0)`, `isRegularPoint_restrict_iff`);
* (RI-3) `ParabolicShiftRegularIffStatement`: the time shift `H ↦ H^{1, t₀}` (open).
-/

set_option autoImplicit false
noncomputable section

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Part 1: the line-rows assembly -/

variable (E) in
/-- **(Lc-1) `LimitRowThm1550ChartBoundsStatement k`, proved**, every `k`. -/
theorem limitRowThm1550ChartBounds (k : ℕ) : LimitRowThm1550ChartBoundsStatement.{u} E k :=
  limitRowThm1550ChartBounds_of_C0_slice (limitRowThm1550ChartC0Bounds E k)
    (limitRowThm1550SliceBounds E k)

variable (E) in
/-- **(L-c) `LimitRowThm1550SubseqCompactnessStatement k`, proved**, every `k`. -/
theorem limitRowThm1550SubseqCompactness (k : ℕ) :
    LimitRowThm1550SubseqCompactnessStatement.{u} E k :=
  limitRowThm1550SubseqCompactness_of_children (limitRowThm1550ChartBounds E k)
    (limitRowThm1550Extraction k)

variable (E) in
/-- **(L-t1) `Thm1550LimitHeatEquationStatement k`, proved**, every `k`. -/
theorem thm1550LimitHeatEquation (k : ℕ) : Thm1550LimitHeatEquationStatement.{u} E k :=
  thm1550LimitHeatEquation_of_sliceBounds (limitRowThm1550SliceBounds E k)

variable (E) in
/-- **(L-t) `Thm1550TimeInvariantStatement k`, proved**, every `k`. -/
theorem thm1550TimeInvariant (k : ℕ) : Thm1550TimeInvariantStatement.{u} E k :=
  thm1550TimeInvariant_of_heatEquation (thm1550LimitHeatEquation E k)

variable (E) in
/-- **(b-lines-Gen) `LimitRowTiedLinesOfTieStatementGen n k`, proved**, every `n` and `k`. -/
theorem limitRowTiedLinesOfTieGen (n k : ℕ) : LimitRowTiedLinesOfTieStatementGen.{u} E n k :=
  limitRowTiedLinesOfTieGen_of_sliceBounds (limitRowThm1550SliceBounds E k)

variable (E) in
/-- **(b-lines) at `n = 4` (`LimitRowTiedLinesOfTieStatement`), proved.** -/
theorem limitRowTiedLinesOfTie : LimitRowTiedLinesOfTieStatement.{u} E :=
  limitRowTiedLinesOfTie_of_sliceBounds (limitRowThm1550SliceBounds E 2)

/-- **α2a′-Gen over (8b-2), ValIsoGen, BasePastRegularIff and ShiftTransportPoint**: hComp-Gen
from (8b-2) (`thm1550Completeness_of_greenZero`, `thm1550SliceGreenZero_of_partition`), child 5
`basePastRepointedIso` and (b-lines-Gen) proved. -/
theorem centredLimitWindowGradientLinesGen'_of_partition_baseChangeChildren {n : ℕ}
    (hP : Thm1550SliceGreenPartitionStatement.{u})
    (h2 : CentredBaseRowValIsoStatementGen.{u} E n) (h4 : BasePastRegularIffStatement.{u})
    (h6 : ShiftTransportPointStatement.{u}) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_baseChangeChildren
    (thm1550Completeness_of_greenZero (thm1550SliceGreenZero_of_partition hP)) h2 h4
    basePastRepointedIso h6 (limitRowTiedLinesOfTieGen E n (n - 2))

/-- **(a′-Gen) over ValIsoGen, BasePastRegularIff and ShiftTransportPoint** (child 5 proved). -/
theorem centredPastBaseChangeTransportGen'_of_threeChildren {n : ℕ}
    (h2 : CentredBaseRowValIsoStatementGen.{u} E n) (h4 : BasePastRegularIffStatement.{u})
    (h6 : ShiftTransportPointStatement.{u}) :
    CentredPastBaseChangeTransportStatementGen'.{u} E n :=
  centredPastBaseChangeTransportGen'_of_children h2 h4 basePastRepointedIso h6

/-- **`CurvatureDecayGenLeaves` over its remaining open fields**: `window`, `compact`,
`hessDimOne`, `timeInv`, `volDensity`, `kernelDeriv`, `pairing` are proved; `baseChange` and
`greenZero` are taken over their children. -/
theorem curvatureDecayGenLeaves_of_open {n : ℕ}
    (h2 : CentredBaseRowValIsoStatementGen.{u} E n) (h4 : BasePastRegularIffStatement.{u})
    (h6 : ShiftTransportPointStatement.{u}) (hP : Thm1550SliceGreenPartitionStatement.{u})
    (linkLip : CentredLimitWindowLinkTimeLipschitzStatementGen.{u} E n)
    (linkPort : CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n)
    (fiberClosed : CentredLimitWindowFiberClosedStatementGen.{u} E n)
    (levelSurvival : CentredLimitWindowLevelSurvivalStatementGen.{u} E n)
    (fiberCompact : CentredLimitWindowFiberCompactStatementGen'.{u} E n) :
    CurvatureDecayGenLeaves.{u} E n :=
  curvatureDecayGenLeaves_of_remaining
    (centredPastBaseChangeTransportGen'_of_threeChildren h2 h4 h6)
    (limitRowThm1550SubseqCompactness E (n - 2)) unitGradientHessianDimOne
    (thm1550TimeInvariant E (n - 2)) (thm1550SliceGreenZero_of_partition hP) linkLip linkPort
    fiberClosed levelSurvival fiberCompact

/-! ## Part 2: `BasePastRegularIffStatement` over (RI-3) -/

section RegularIff

open Set _root_.MeasureTheory _root_.Bamler _root_.Bamler.MetricFlowPair _root_.Bamler.MetricFlow

/-- Regularity is unchanged by a restriction to the open negative times (any universe). -/
theorem isRegularPoint_restrict_Iio_iff' {I : Set ℝ} {F : MetricFlow.{u} I}
    (hJI : Iio (0 : ℝ) ⊆ I) (x : (F.restrict hJI).SpaceTime) :
    (F.restrict hJI).IsRegularPoint x ↔
      F.IsRegularPoint (F.restrictSpaceTimeEquiv hJI x).val := by
  refine isRegularPoint_restrict_iff hJI ordConnected_Iio
    (isOpen_Iio.preimage continuous_subtype_val) (fun t ε hε => ?_) x
  have ht : (t : ℝ) < 0 := t.2
  exact ⟨(t : ℝ) - ε / 2, show (t : ℝ) - ε / 2 < 0 by linarith, by linarith, by linarith⟩

/-- **(RI-1) the support pair keeps regular points before `0`**: for a conjugate heat flow `μ`
on a flow over `(-∞, 0]` with full support at every time `s < 0`, a point at a time `t < 0` is
regular in the support pair iff its image under the support inclusion is regular. -/
def SupportPairRegularIffStatement : Prop :=
  ∀ (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow)
    (hfull : ∀ s : Iic (0 : ℝ), (s : ℝ) < 0 →
      (μ.probability s : Measure (F.Slice s)).support = univ)
    (t : Iic (0 : ℝ)) (ht : (t : ℝ) < 0) (u : F.Slice t),
    (⟨t, (ofConjugateHeatFlowSupportSliceIsometry μ t (hfull t ht)).symm u⟩ :
        (ofConjugateHeatFlowSupport μ).flow.SpaceTime) ∈
        (ofConjugateHeatFlowSupport μ).flow.regularPart ↔
      (⟨t, u⟩ : F.SpaceTime) ∈ F.regularPart

/-- **(RI-2) restriction to `(-∞, 0]` keeps regular points before `0`.** -/
def RestrictIicRegularIffStatement : Prop :=
  ∀ {I : Set ℝ} (G : MetricFlow.{u} I) (hK : Iic (0 : ℝ) ⊆ I) (t : Iic (0 : ℝ)),
    (t : ℝ) < 0 → ∀ u : G.Slice ⟨t, hK t.2⟩,
      (⟨t, u⟩ : (G.restrict hK).SpaceTime) ∈ (G.restrict hK).regularPart ↔
        (⟨⟨t, hK t.2⟩, u⟩ : G.SpaceTime) ∈ G.regularPart

/-- **(RI-3) the time shift keeps regular points** (Bamler II Definition 9.11 and Lemma 3.4 at
scale `1`): `(t', w)` is regular in `H^{1, t₀}` iff `(t' - t₀, w)` is regular in `H`.

*Why true (route).* (⇒) `unshiftChart d (isHomeomorph_shiftSpaceTime H t₀) (shiftChartHeat d)
(shiftChartConjugate d)` (`CentredRegularRicciTransportProof.lean:242`) turns a regular chart
`d` of `H^{1, t₀}` at `(t', w)` into one of `H` at `(t' - t₀, w)`; its times `(· + t₀)⁻¹' d.times`
are a neighbourhood of `t' - t₀` within `I`. (⇐) the same construction for `H^{1, t₀}` and the
shift `-t₀`, composed with the flow isometry `(H^{1, t₀})^{1, -t₀} ≅ H` (`mapFlowIsometry`). -/
def ParabolicShiftRegularIffStatement : Prop :=
  ∀ {I : Set ℝ} (H : MetricFlow.{u} I) (t₀ : ℝ) (t' : parabolicTimes I 1 t₀)
    (w : H.Slice (parabolicPreTime t')),
    (⟨t', H.parabolicRescaleEquiv 1 t₀ t' w⟩ : (H.parabolicRescale 1 t₀).SpaceTime) ∈
        (H.parabolicRescale 1 t₀).regularPart ↔
      (⟨parabolicPreTime t', w⟩ : H.SpaceTime) ∈ H.regularPart

/-- **(RI-1) proved.** -/
theorem supportPairRegularIff : SupportPairRegularIffStatement.{u} := by
  intro F μ hfull t ht u
  have hJ : Iio (0 : ℝ) ⊆ Iic 0 := Iio_subset_Iic_self
  let e := ofConjugateHeatFlowSupportFlowIsometry μ hJ fun s => hfull ⟨s, hJ s.2⟩ s.2
  let x' : ((ofConjugateHeatFlowSupport μ).flow.restrict hJ).SpaceTime :=
    ⟨⟨t, ht⟩, (ofConjugateHeatFlowSupportSliceIsometry μ t (hfull t ht)).symm u⟩
  have h1 := isRegularPoint_restrict_Iio_iff' hJ x'
  have h2 := e.isRegularPoint_iff x'
  have h3 := isRegularPoint_restrict_Iio_iff' (F := F) hJ (e.spaceTimeEquiv x')
  exact h1.symm.trans (h2.symm.trans h3)

/-- **(RI-2) proved.** -/
theorem restrictIicRegularIff : RestrictIicRegularIffStatement.{u} := by
  intro I G hK t ht u
  have hJ : Iio (0 : ℝ) ⊆ Iic 0 := Iio_subset_Iic_self
  let x' : ((G.restrict hK).restrict hJ).SpaceTime := ⟨⟨t, ht⟩, u⟩
  let x'' : (G.restrict (hJ.trans hK)).SpaceTime := ⟨⟨t, ht⟩, u⟩
  have h1 := isRegularPoint_restrict_Iio_iff' hJ x'
  have h2 := isRegularPoint_restrict_Iio_iff' (hJ.trans hK) x''
  exact h1.symm.trans h2

/-- **Child 4 `BasePastRegularIffStatement` over (RI-1), (RI-2), (RI-3).** -/
theorem basePastRegularIff_of_children (h1 : SupportPairRegularIffStatement.{u})
    (h2 : RestrictIicRegularIffStatement.{u}) (h3 : ParabolicShiftRegularIffStatement.{u}) :
    BasePastRegularIffStatement.{u} := by
  intro R x hR t t' ht hlt v
  have ht' : (t' : ℝ) < 0 := by rw [ht]; linarith
  let t'' : parabolicTimes R.times 1 (-(x.time : ℝ)) := ⟨t', BasePast.iic_subset R x hR t'.2⟩
  have hpre : t = parabolicPreTime t'' := Subtype.ext (by simp [t'', ht])
  rw [← spaceTime_mk_sliceCongr R.flow hpre v]
  refine (h3 R.flow _ t'' (R.flow.sliceCongr hpre v)).symm.trans ?_
  refine (h2 _ (BasePast.iic_subset R x hR) t' ht' _).symm.trans ?_
  exact (h1 (BasePast.flow R x hR) (BasePast.kernel R x hR)
    (fun s hs => BasePast.kernel_support_eq_univ R x hR s hs) t' ht' _).symm

/-- **Child 4 `BasePastRegularIffStatement` over (RI-3) alone.** -/
theorem basePastRegularIff_of_shift (h3 : ParabolicShiftRegularIffStatement.{u}) :
    BasePastRegularIffStatement.{u} :=
  basePastRegularIff_of_children supportPairRegularIff restrictIicRegularIff h3

/-- **α2a′-Gen over (8b-2), ValIsoGen, (RI-3) and ShiftTransportPoint.** -/
theorem centredLimitWindowGradientLinesGen'_of_partition_shiftChildren {n : ℕ}
    (hP : Thm1550SliceGreenPartitionStatement.{u})
    (h2 : CentredBaseRowValIsoStatementGen.{u} E n)
    (hRI : ParabolicShiftRegularIffStatement.{u}) (h6 : ShiftTransportPointStatement.{u}) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_partition_baseChangeChildren hP h2
    (basePastRegularIff_of_shift hRI) h6

end RegularIff

end RicciFlow.Bamler.Structure

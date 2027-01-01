/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitComponentForwardSurvivalGenSplit
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentGenSplit
import RicciFlow.Bamler.Structure.CentredPastTiedLimitGenProof
import RicciFlow.Bamler.Structure.LimitRowSplittingCoordBoundGenProof
import RicciFlow.Bamler.Structure.LimitRowTiedLinesOfTieGenProof
import RicciFlow.Bamler.Structure.LimitRowThm1550SubseqLimitGenSplit
import RicciFlow.Bamler.Structure.LimitRowKernelTiedWindowMapsProof
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberOriginGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberConstancyGenSplit
import RicciFlow.Bamler.Structure.LimitRowWindowFixedShiftStageProof
import RicciFlow.Bamler.Structure.Thm1550CompletenessTwoChildren
import RicciFlow.Bamler.Structure.Thm1550AndChartsDevelopOpenBindings
import RicciFlow.Bamler.Structure.Thm1550LineSliceContinuityProof
import RicciFlow.Bamler.Structure.Thm1550LineSliceGreenBoundChildren
import RicciFlow.Bamler.Structure.Thm1550LineSliceDiffUnderProof
import RicciFlow.Bamler.Structure.Thm1550LineSliceGreenIdentityProof
import RicciFlow.Bamler.Structure.Thm1550LineSliceGreenIdentitySmoothProof
import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesClosed
import RicciFlow.Bamler.Structure.UnitLineExtensionProof
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayGenSplit
import RicciFlow.Bamler.Structure.CentredPoleForwardEntropyGenProof
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalGenProof
import RicciFlow.Bamler.Structure.CentredBaseKernelChartSliceIdentificationGenProof
import RicciFlow.Bamler.Structure.CentredLimitPastSplittingGenProof
import RicciFlow.Bamler.Structure.CentredLimitBallCaptureGenProof
import RicciFlow.Bamler.Structure.CentredPastFlatChartsGenSplit
import RicciFlow.Bamler.Structure.NearlyFlatExpChartsGenSplit
import RicciFlow.Bamler.Structure.PastWindowOfSliceGenProof
import RicciFlow.Bamler.Structure.PastSliceEntropyShiftGenProof
import RicciFlow.Bamler.Structure.CentredPoleCylinderSupBoundGenProof

/-! # Curvature decay (general `n`) and headline A over the current frontier (job J266)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7146) and Theorem 15.50 (lines 5331–5434). Glue only, no new mathematics:
every closer below substitutes committed proved theorems into committed `_of_children`
closers.

## Substitutions

* (a) FiberSurvivalGen: `centredLimitFiberSurvivalGen` (J262, no hypotheses);
* decay children (1)–(4), (6): `centredPoleForwardEntropyGen`, `centredLimitCentreClaimGen`,
  `centredLimitPastSplittingGen_of_kernelFloor centredBaseKernelFloorGen`,
  `centredLimitPastRicciFlatGen`, `centredLimitBallCaptureGen`;
* A's other children: `nearlyFlatExpChartsGen`, `pastWindowOfSliceGen`,
  `centredPastFlatChartsInjectiveGen_of_decay`, `centredPastLinearCoordinatesGen_of_charts`;
* (b-α) ⇐ α2a′, α3a′, α3b′ (`centredLimitFlatTranslationSliceGen_of_remaining`, J186);
* α2a′ ⇐ (W-Gen), hComp-Gen, (a′-Gen), (b-lines-Gen)
  (`centredLimitWindowGradientLinesGen'_of_comp_lines`); (b-lines-Gen) ⇐ the proved (W)
  `limitRowKernelTiedWindowMaps` and (L-Gen) ⇐ (L-c), (L-h1), (L-t);
* hComp-Gen = Thm 15.50 (v) ⇐ the line constancy and the proved local-lines and extension
  children; the constancy ⇐ the slice Green bound (slice continuity proved) ⇐ DiffUnder
  (volume density, kernel-derivative local bound) and the Green identity (Green zero, pairing
  continuity; chart smoothness proved);
* α3a′ ⇐ κ1-Gen, κ3-Gen, κ4-Gen; κ1-Gen ⇐ time Lipschitz, early-drift port and the proved
  leaf 17 `centredLimitWindowLinkStepCaptureGen`.

## The open leaves (fields of `CurvatureDecayGenLeaves E n`)

`window` (W-Gen), `baseChange` (a′-Gen), `compact` (L-c), `hessDimOne` (L-h1), `timeInv`
(L-t), `volDensity`, `kernelDeriv`, `greenZero`, `pairing` (Thm 15.50 (v) generic leaves),
`linkLip` (κ1b-1-Gen), `linkPort` (κ1b-2-P-Gen), `fiberClosed` (κ3-Gen), `levelSurvival`
(κ4-Gen), `fiberCompact` (α3b′). -/

set_option autoImplicit false
noncomputable section

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## One-step closers -/

/-- **Decay child (5), FlatComponentGen, over (b-α) alone**: child (a) is the proved
`centredLimitFiberSurvivalGen`. -/
theorem centredLimitFlatComponentGen_of_translationSlice' {n : ℕ}
    (hα : CentredLimitFlatTranslationSliceStatementGen.{u} E n) :
    CentredLimitFlatComponentStatementGen.{u} E n :=
  centredLimitFlatComponentGen_of_fiber_translationSlice centredLimitFiberSurvivalGen hα

/-- **FlatComponentGen over α2a′, α3a′, α3b′.** -/
theorem centredLimitFlatComponentGen_of_remaining {n : ℕ}
    (h2a : CentredLimitWindowGradientLinesStatementGen'.{u} E n)
    (h3a : CentredLimitWindowFiberOriginStatementGen'.{u} E n)
    (h3b : CentredLimitWindowFiberCompactStatementGen'.{u} E n) :
    CentredLimitFlatComponentStatementGen.{u} E n :=
  centredLimitFlatComponentGen_of_translationSlice'
    (centredLimitFlatTranslationSliceGen_of_remaining h2a h3a h3b)

/-- **The past curvature decay (general `n`) over FlatComponentGen alone**: children (1)–(4)
and (6) are proved. -/
theorem centredPastCurvatureDecayGen_of_flatComponent {n : ℕ}
    (hcomp : CentredLimitFlatComponentStatementGen.{u} E n) :
    CentredPastCurvatureDecayStatementGen.{u} E n :=
  centredPastCurvatureDecayGen_of_children centredPoleForwardEntropyGen centredLimitCentreClaimGen
    (centredLimitPastSplittingGen_of_kernelFloor centredBaseKernelFloorGen)
    centredLimitPastRicciFlatGen hcomp (centredLimitBallCaptureGen n)

/-- **The past curvature decay (general `n`) over (b-α) alone.** -/
theorem centredPastCurvatureDecayGen_of_translationSlice {n : ℕ}
    (hα : CentredLimitFlatTranslationSliceStatementGen.{u} E n) :
    CentredPastCurvatureDecayStatementGen.{u} E n :=
  centredPastCurvatureDecayGen_of_flatComponent
    (centredLimitFlatComponentGen_of_translationSlice' hα)

/-- **The past curvature decay (general `n`) over α2a′, α3a′, α3b′.** -/
theorem centredPastCurvatureDecayGen_of_remaining {n : ℕ}
    (h2a : CentredLimitWindowGradientLinesStatementGen'.{u} E n)
    (h3a : CentredLimitWindowFiberOriginStatementGen'.{u} E n)
    (h3b : CentredLimitWindowFiberCompactStatementGen'.{u} E n) :
    CentredPastCurvatureDecayStatementGen.{u} E n :=
  centredPastCurvatureDecayGen_of_flatComponent
    (centredLimitFlatComponentGen_of_remaining h2a h3a h3b)

/-- **Headline A (`CentredPastFlatChartsStatementGen`) over the curvature decay alone**:
children (2), (3) proved, (4) from the decay, (5) from A1 and the proved Laplacian bound. -/
theorem centredPastFlatChartsGen_of_decay {n : ℕ}
    (hdec : CentredPastCurvatureDecayStatementGen.{u} E n) :
    CentredPastFlatChartsStatementGen.{u} E n := by
  have hA1 : CentredPastFlatLimitChartsStatementGen.{u} E n :=
    centredPastFlatLimitChartsGen_of_children
      (centredPastFlatDevelopingChartsGen_of_children hdec (nearlyFlatExpChartsGen n)
        (pastWindowOfSliceGen n))
      (centredPastFlatChartsInjectiveGen_of_decay hdec)
  exact centredPastFlatChartsGen_of_limitCharts hA1
    (centredPastLinearCoordinatesGen_of_charts hA1)

/-- **Headline A over α2a′, α3a′, α3b′.** -/
theorem centredPastFlatChartsGen_of_remaining {n : ℕ}
    (h2a : CentredLimitWindowGradientLinesStatementGen'.{u} E n)
    (h3a : CentredLimitWindowFiberOriginStatementGen'.{u} E n)
    (h3b : CentredLimitWindowFiberCompactStatementGen'.{u} E n) :
    CentredPastFlatChartsStatementGen.{u} E n :=
  centredPastFlatChartsGen_of_decay (centredPastCurvatureDecayGen_of_remaining h2a h3a h3b)

/-! ## The α2a′ and α3a′ subtrees down to their open leaves -/

/-- **Theorem 15.50 (v) (`Thm1550CompletenessStatement`) over its four generic open leaves**:
volume density and kernel-derivative local bound (DiffUnder), Green zero and pairing continuity
(Green identity). -/
theorem thm1550Completeness_of_greenLeaves {n Δ k : ℕ}
    (hvol : RegularSliceVolumeDensityStatement.{u})
    (hkd : Thm1550LineKernelDerivLocalBoundStatement.{u})
    (hgz : Thm1550SliceGreenZeroStatement.{u})
    (hpc : Thm1550SlicePairingContinuousStatement.{u}) :
    Thm1550CompletenessStatement.{u} E n Δ k :=
  thm1550Completeness_of_children
    (thm1550EntropyLineConstancy_of_openLeaves thm1550LineSliceContinuity
      (thm1550LineSliceGreenBound_of_children k (thm1550LineSliceDiffUnder_of_children hvol hkd)
        (thm1550LineSliceGreenIdentity_of_children k hgz hpc thm1550CutWeightChartSmooth)))
    (thm1550EntropyLocalLines E) unitLineExtension

/-- **α2a′-Gen over its open leaves**: (W-Gen), (a′-Gen), (L-c), (L-h1), (L-t) and the four
Theorem 15.50 (v) leaves. -/
theorem centredLimitWindowGradientLinesGen'_of_leaves {n : ℕ}
    (hW : CentredPastWindowTiedLimitStatementGen.{u} E n)
    (ha' : CentredPastBaseChangeTransportStatementGen'.{u} E n)
    (hLc : LimitRowThm1550SubseqCompactnessStatement.{u} E (n - 2))
    (hH1 : UnitGradientHessianDimOneStatement.{u})
    (hLt : Thm1550TimeInvariantStatement.{u} E (n - 2))
    (hvol : RegularSliceVolumeDensityStatement.{u})
    (hkd : Thm1550LineKernelDerivLocalBoundStatement.{u})
    (hgz : Thm1550SliceGreenZeroStatement.{u})
    (hpc : Thm1550SlicePairingContinuousStatement.{u}) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_comp_lines hW
    (thm1550Completeness_of_greenLeaves hvol hkd hgz hpc) ha'
    (limitRowTiedLinesOfTieGen_of_children limitRowKernelTiedWindowMaps
      (limitRowThm1550SubseqLimitGen_of_children hLc hH1 hLt))

/-- **α3a′-Gen over its open leaves**: (κ1b-1-Gen), (κ1b-2-P-Gen), (κ3-Gen), (κ4-Gen); leaf 17
is the proved `centredLimitWindowLinkStepCaptureGen`. -/
theorem centredLimitWindowFiberOriginGen'_of_leaves {n : ℕ}
    (hlip : CentredLimitWindowLinkTimeLipschitzStatementGen.{u} E n)
    (hport : CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n)
    (hclosed : CentredLimitWindowFiberClosedStatementGen.{u} E n)
    (hlevel : CentredLimitWindowLevelSurvivalStatementGen.{u} E n) :
    CentredLimitWindowFiberOriginStatementGen'.{u} E n :=
  centredLimitWindowFiberOriginGen_of_children
    (centredLimitWindowFiberConstancyGen_of_openChildren hlip hport
      (centredLimitWindowLinkStepCaptureGen n))
    hclosed hlevel

/-! ## The frontier bundle -/

/-- **The open leaves of the general-`n` curvature decay and of headline A** (after J262).
A conjunction of committed frozen leaf Props; nothing else. -/
structure CurvatureDecayGenLeaves (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) : Prop where
  window : CentredPastWindowTiedLimitStatementGen.{u} E n
  baseChange : CentredPastBaseChangeTransportStatementGen'.{u} E n
  compact : LimitRowThm1550SubseqCompactnessStatement.{u} E (n - 2)
  hessDimOne : UnitGradientHessianDimOneStatement.{u}
  timeInv : Thm1550TimeInvariantStatement.{u} E (n - 2)
  volDensity : RegularSliceVolumeDensityStatement.{u}
  kernelDeriv : Thm1550LineKernelDerivLocalBoundStatement.{u}
  greenZero : Thm1550SliceGreenZeroStatement.{u}
  pairing : Thm1550SlicePairingContinuousStatement.{u}
  linkLip : CentredLimitWindowLinkTimeLipschitzStatementGen.{u} E n
  linkPort : CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n
  fiberClosed : CentredLimitWindowFiberClosedStatementGen.{u} E n
  levelSurvival : CentredLimitWindowLevelSurvivalStatementGen.{u} E n
  fiberCompact : CentredLimitWindowFiberCompactStatementGen'.{u} E n

namespace CurvatureDecayGenLeaves

variable {n : ℕ}

/-- (b-α) from the frontier leaves. -/
theorem translationSlice (h : CurvatureDecayGenLeaves.{u} E n) :
    CentredLimitFlatTranslationSliceStatementGen.{u} E n :=
  centredLimitFlatTranslationSliceGen_of_remaining
    (centredLimitWindowGradientLinesGen'_of_leaves h.window h.baseChange h.compact h.hessDimOne
      h.timeInv h.volDensity h.kernelDeriv h.greenZero h.pairing)
    (centredLimitWindowFiberOriginGen'_of_leaves h.linkLip h.linkPort h.fiberClosed
      h.levelSurvival)
    h.fiberCompact

/-- FlatComponentGen from the frontier leaves. -/
theorem flatComponent (h : CurvatureDecayGenLeaves.{u} E n) :
    CentredLimitFlatComponentStatementGen.{u} E n :=
  centredLimitFlatComponentGen_of_translationSlice' h.translationSlice

/-- **The past curvature decay (general `n`) from the frontier leaves.** -/
theorem decay (h : CurvatureDecayGenLeaves.{u} E n) :
    CentredPastCurvatureDecayStatementGen.{u} E n :=
  centredPastCurvatureDecayGen_of_translationSlice h.translationSlice

/-- **Headline A (general `n`) from the frontier leaves.** -/
theorem pastFlatCharts (h : CurvatureDecayGenLeaves.{u} E n) :
    CentredPastFlatChartsStatementGen.{u} E n :=
  centredPastFlatChartsGen_of_decay h.decay

end CurvatureDecayGenLeaves

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLaplacianJetMetricProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevCentreKernelDistProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarWorldlineCurvProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarSliceGradBoundProof
import RicciFlow.Analysis.Manifold.RiemannianLocalLipGradProof

/-! # (FP) at the regular-part level, and (E12), hSC, hFarCoord over (CB-y) (job J598)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 and 7262–7277 (Claim `Cl_x_pp_no_expansion`); Bamler II (arXiv:2102.07055)
compactness and Thm 9.31.

**(FP) is an immediate consequence of the `ℛ`-level leaves.** The frozen
`WeakBckwdsDevStaticConeFarPointLimitStatement` is the conclusion of
`weakBckwdsDevStaticConeFarPointLimit_of_slabLimit` over the slab-limit input
`WeakBckwdsDevSlabLimitStatement`. That input is `weakBckwdsDevSlabLimit_of_flatRegion` over
(B2) and (B3), and (B3) is `weakBckwdsDevSlabFarLimitFlatRegion_of_children` over

* (B3-a) static extension, `weakBckwdsDevSlabLimitStaticExtension_of_survival` with the proved
  (a-2-i) `weakBckwdsDevSlabLimitChartRegular` and the leaf hsv (a-2-ii);
* (B3-b) the far-limit flat slice, `weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall'` over the
  leaf hFS (b-1′);
* (B3-c) the leaf hB3c.

This is exactly the chain J576 uses inside `weakBckwdsFlatDevelopmentWA_of_regularBall'` for (SC);
here it stops at the slab-limit input and reads off (FP) instead of (SC). So
`weakBckwdsDevStaticConeFarPointLimit_of_regularBall'` needs hB2, hsv, hFS, hB3c and nothing else.

**The angle floor.** No single-circle step occurs on this route. The half-angle floor `α₀` is the
one produced by hFS (b-1′) for the given `L`; it is not taken from the field `L.Link`. (J589
noted that a floor read off `L.Link` can fail: the floor has to come from the level set
`N_L = {f∞ = W∞ + 1/(4τ∞), y∞ = 0}`, and that is the content of (b-1′)'s child (F-ang).)

**Consumers.** With (FP) discharged, J591's reduced (E12) closer
`weakBckwdsDevFarCentreEarlyChart_of_coordBound` needs only (CB-y) and the four leaves. Then

* hSC (IG-SC) `weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart` (J573);
* hFarCoord: (SC-E) `weakBckwdsDevNoExpansionFarEarlyChart_of_centreChart` (J573), (WC-x′)
  `weakBckwdsDevFarWorldlineCurv_of_farEarlyChart` (J578), and
  `weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv_lipI` (J579) with the proved (lip-I)
  `riemannianLocalLipOfGradBound` (J580).

`weakBckwdsFlatDevelopmentWA_of_coordBound` is J586's nine-binder closer
`weakBckwdsFlatDevelopmentWA_of_regularBall''` with hSC and hFarCoord replaced by (CB-y): eight
binders (hB2, hsv, hFS, hB3c, hKPlo′, hKPup, hFCQ, hCy).

Guard: no lemma proved through `LemWeakBckwdsPseudo`, (SC), (SCa), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1), (K1-a) or a `CurvBall` pseudolocality lemma is used, and neither are
hb1/hb2 or the slice-level chain (S-a)/(S-a2..4). There is no `hstar`, no
`NashRowOriginalRadius*`, no Lem_tdrrm (g) constant, and no `hessTensorAt` in any statement.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(FP) over the `ℛ`-level leaves hB2, hsv, hFS (b-1′), hB3c.** The slab-limit input from
(B2) and (B3). (B3) comes from (B3-a), which is the proved (a-2-i) plus hsv, from (B3-b), which
is the proved glue over (b-1′), and from (B3-c). Then (FP) follows through J185's closer. -/
theorem weakBckwdsDevStaticConeFarPointLimit_of_regularBall'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E :=
  weakBckwdsDevStaticConeFarPointLimit_of_slabLimit
    (weakBckwdsDevSlabLimit_of_flatRegion hB2
      (weakBckwdsDevSlabFarLimitFlatRegion_of_children
        (weakBckwdsDevSlabLimitStaticExtension_of_survival weakBckwdsDevSlabLimitChartRegular hsv)
        (weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall' hFS) hB3c))

/-- **(E12) over (CB-y) and the `ℛ`-level leaves.** J591's reduced closer with (FP) from
`weakBckwdsDevStaticConeFarPointLimit_of_regularBall'`. -/
theorem weakBckwdsDevFarCentreEarlyChart_of_regularBall'
    (hCy : WeakBckwdsDevFarCentreCoordBoundStatement.{u} E)
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevFarCentreEarlyChartStatement.{u} E :=
  weakBckwdsDevFarCentreEarlyChart_of_coordBound hCy
    (weakBckwdsDevStaticConeFarPointLimit_of_regularBall' hB2 hsv hFS hB3c)

/-- **hSC (IG-SC) over (CB-y) and the `ℛ`-level leaves**, through J573's
`weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart`. -/
theorem weakBckwdsDevNoExpansionCurvBallSliceChart_of_regularBall'
    (hCy : WeakBckwdsDevFarCentreCoordBoundStatement.{u} E)
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart
    (weakBckwdsDevFarCentreEarlyChart_of_regularBall' hCy hB2 hsv hFS hB3c)

/-- **hFarCoord over (CB-y) and the `ℛ`-level leaves.** (E12) gives (SC-E) (J573), which gives
(WC-x′) (J578). Then J579's closer applies, with (lip-G) and (lip-I) proved. -/
theorem weakBckwdsDevNoExpansionFarCoordBound_of_regularBall'
    (hCy : WeakBckwdsDevFarCentreCoordBoundStatement.{u} E)
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E :=
  weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv_lipI
    (weakBckwdsDevFarWorldlineCurv_of_farEarlyChart
      (weakBckwdsDevNoExpansionFarEarlyChart_of_centreChart
        (weakBckwdsDevFarCentreEarlyChart_of_regularBall' hCy hB2 hsv hFS hB3c)))
    RicciFlow.Analysis.Manifold.riemannianLocalLipOfGradBound

/-- **hDevWA with hSC and hFarCoord replaced by (CB-y).** J586's
`weakBckwdsFlatDevelopmentWA_of_regularBall''` with the two closers above. Eight open binders:
hB2, hsv, hFS, hB3c, hKPlo′, hKPup, hFCQ, hCy. -/
theorem weakBckwdsFlatDevelopmentWA_of_coordBound
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hCy : WeakBckwdsDevFarCentreCoordBoundStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_regularBall'' hB2 hsv hFS hB3c hKPlo' hKPup hFCQ
    (weakBckwdsDevNoExpansionCurvBallSliceChart_of_regularBall' hCy hB2 hsv hFS hB3c)
    (weakBckwdsDevNoExpansionFarCoordBound_of_regularBall' hCy hB2 hsv hFS hB3c)

end RicciFlow.Bamler.Structure

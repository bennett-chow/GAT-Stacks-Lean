/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineSurvivalBandRedesign
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAFiveLeaves

/-! # hDevWA over six band leaves: hB2, hsv_band, hFS, (BM), hB3c, (KS-L) (J639)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199 and l.7262–7277. Assembly only: J631's five-leaf closer with J624's band redesign of
the survival binder in place of hsv.

* **(FP)** `weakBckwdsDevStaticConeFarPointLimit_of_bandSurvival`: J185's
  `weakBckwdsDevStaticConeFarPointLimit_of_slabLimit` over the slab-limit input
  `weakBckwdsDevSlabLimit_of_flatRegion` from (B2) and (B3), with (B3) from J624's
  `weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival` over hsv_band, (b-1′), (BM), (B3-c).
  This mirrors J598's `weakBckwdsDevStaticConeFarPointLimit_of_regularBall'` and J607's
  `weakBckwdsDevStaticConeFarPointLimit_of_flatSurvival`.
* **hKPup** `weakBckwdsDevKPup_of_bandSurvival`: (FP) and the proved (OAy-2a) (J622
  `weakBckwdsDevOffAxisPoleSecondMoment`) give (PD) (J602), and (PD) gives hKPup (J593).
* **hKPlo′** `weakBckwdsDevKPlo'_of_bandSurvival`: (FP) and (OAy-2a) give (PD-b) (J602); with
  (KS-L) this gives hKPlo′ (J593).
* **Closer** `weakBckwdsFlatDevelopmentWA_of_bandSixLeaves`: J624's
  `weakBckwdsFlatDevelopmentWA_of_bandSurvival` with hKPlo′ and hKPup discharged.

No step uses the full hsv `WeakBckwdsDevSlabLimitWorldlineSurvivalStatement`: the only survival
input is hsv_band, consumed by `weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival`. No `hstar`,
`NashRowOriginalRadius*`, `hessTensorAt`, SC / SC-a / FX / WC1 / WC2 / PW-* / K′ / D / D-K / K1 /
K1-a / `LemWeakBckwdsPseudo` / `CurvBall` lemma, `Box216BridgeTransport`, spine box or hDevWA
assumption is used.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(FP) over hB2, hsv_band, hFS (b-1′), (BM), hB3c.** The slab-limit input from (B2) and
(B3), with (B3) from J624's band flow-box glue. -/
theorem weakBckwdsDevStaticConeFarPointLimit_of_bandSurvival
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E :=
  weakBckwdsDevStaticConeFarPointLimit_of_slabLimit
    (weakBckwdsDevSlabLimit_of_flatRegion hB2
      (weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival hsb hFS hBM hB3c))

/-- **hKPup over hB2, hsv_band, hFS, (BM), hB3c**: (FP) over the band and the proved (OAy-2a)
give (PD), and (PD) gives (KP-up). -/
theorem weakBckwdsDevKPup_of_bandSurvival
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E :=
  weakBckwdsDevStaticConeFarMomentUpper_of_poleDrift
    (weakBckwdsDevStaticConeFarPoleDrift_of_secondMoment weakBckwdsDevOffAxisPoleSecondMoment
      (weakBckwdsDevStaticConeFarPointLimit_of_bandSurvival hB2 hsb hFS hBM hB3c))

/-- **hKPlo′ over (KS-L) and hB2, hsv_band, hFS, (BM), hB3c**: (FP) over the band and the proved
(OAy-2a) give (PD-b); (KS-L) and (PD-b) give (KP-lo′). -/
theorem weakBckwdsDevKPlo'_of_bandSurvival
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E)
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E :=
  weakBckwdsDevStaticConeBaseMomentLower'_of_slabSeparation hKSL
    (weakBckwdsDevStaticConeBasePoleDrift_of_secondMoment weakBckwdsDevOffAxisPoleSecondMoment
      (weakBckwdsDevStaticConeFarPointLimit_of_bandSurvival hB2 hsb hFS hBM hB3c))

/-- **hDevWA over six band leaves.** J624's `weakBckwdsFlatDevelopmentWA_of_bandSurvival` with
hKPlo′ and hKPup discharged above. Open binders: hB2, hsv_band, hFS (b-1′), (BM), hB3c, (KS-L).
-/
theorem weakBckwdsFlatDevelopmentWA_of_bandSixLeaves
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_bandSurvival hB2 hsb hFS hBM hB3c
    (weakBckwdsDevKPlo'_of_bandSurvival hKSL hB2 hsb hFS hBM hB3c)
    (weakBckwdsDevKPup_of_bandSurvival hB2 hsb hFS hBM hB3c)

end RicciFlow.Bamler.Structure

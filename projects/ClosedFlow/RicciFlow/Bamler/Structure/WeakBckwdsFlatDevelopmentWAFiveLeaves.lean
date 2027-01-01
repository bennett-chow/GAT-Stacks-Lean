/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWARegularLeaves
import RicciFlow.Bamler.Structure.WeakBckwdsDevOffAxisEarlyChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevOffAxisPoleShiftedGradEnergyProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeBaseKernelSeparationProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarMomentUpperProof

/-! # hDevWA over five leaves: hB2, hsv, hFS, hB3c, (KS-L) (J631)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. Assembly only.

* **hKPup** `weakBckwdsDevKPup_of_regularBall`: (FP) from hB2, hsv, hFS, hB3c (J598
  `weakBckwdsDevStaticConeFarPointLimit_of_regularBall'`), with the proved (OAy-2a) (J622
  `weakBckwdsDevOffAxisPoleSecondMoment`) gives (PD) (J602
  `weakBckwdsDevStaticConeFarPoleDrift_of_secondMoment`), and (PD) gives hKPup (J593
  `weakBckwdsDevStaticConeFarMomentUpper_of_poleDrift`).
* **hKPlo′** `weakBckwdsDevKPlo'_of_slabSeparation`: the same (FP) and (OAy-2a) give (PD-b)
  (J602 `weakBckwdsDevStaticConeBasePoleDrift_of_secondMoment`); with (KS-L) this gives hKPlo′
  (J593 `weakBckwdsDevStaticConeBaseMomentLower'_of_slabSeparation`).
* **Closer** `weakBckwdsFlatDevelopmentWA_of_fiveLeaves`: J606's
  `weakBckwdsFlatDevelopmentWA_of_regularLeaves` with hKPlo′ and hKPup discharged.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, SC / FX / WC1 / WC2 / PW-* / K′ / D / D-K /
K1 / K1-a / `LemWeakBckwdsPseudo` / `CurvBall` lemma, spine box or hDevWA assumption is used.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **hKPup over the `ℛ`-level leaves hB2, hsv, hFS, hB3c**: (FP) and the proved (OAy-2a)
give (PD), and (PD) gives (KP-up). -/
theorem weakBckwdsDevKPup_of_regularBall
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E :=
  weakBckwdsDevStaticConeFarMomentUpper_of_poleDrift
    (weakBckwdsDevStaticConeFarPoleDrift_of_secondMoment weakBckwdsDevOffAxisPoleSecondMoment
      (weakBckwdsDevStaticConeFarPointLimit_of_regularBall' hB2 hsv hFS hB3c))

/-- **hKPlo′ over (KS-L) and the `ℛ`-level leaves hB2, hsv, hFS, hB3c**: (FP) and the proved
(OAy-2a) give (PD-b); (KS-L) and (PD-b) give (KP-lo′). -/
theorem weakBckwdsDevKPlo'_of_slabSeparation
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E)
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E :=
  weakBckwdsDevStaticConeBaseMomentLower'_of_slabSeparation hKSL
    (weakBckwdsDevStaticConeBasePoleDrift_of_secondMoment weakBckwdsDevOffAxisPoleSecondMoment
      (weakBckwdsDevStaticConeFarPointLimit_of_regularBall' hB2 hsv hFS hB3c))

/-- **hDevWA over five leaves.** J606's `weakBckwdsFlatDevelopmentWA_of_regularLeaves` with
hKPlo′ and hKPup discharged above. Open binders: hB2, hsv, hFS, hB3c, hKSL. -/
theorem weakBckwdsFlatDevelopmentWA_of_fiveLeaves
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_regularLeaves hB2 hsv hFS hB3c
    (weakBckwdsDevKPlo'_of_slabSeparation hKSL hB2 hsv hFS hB3c)
    (weakBckwdsDevKPup_of_regularBall hB2 hsv hFS hB3c)

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowChartCoeffTendstoProof
import RicciFlow.Bamler.Structure.CentredWindowRowKernelShiftAnyWindowProof
import RicciFlow.Bamler.Structure.CentredPastWindowCoordBoundProof
import RicciFlow.Bamler.Structure.CentredPastWindowTiedLimitChildrenPrime
import RicciFlow.Bamler.Structure.LimitRowWindowTiedCompactnessProof
import RicciFlow.Bamler.Structure.LimitRowGlueMovingPointProof
import RicciFlow.Bamler.Structure.LimitRowGlueCaptureProof
import RicciFlow.Bamler.Structure.LimitRowSliceChartCaptureAtRegular
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof
import RicciFlow.Bamler.Structure.RiemannianTransplantChangeOfVariablesChildren
import RicciFlow.Bamler.Structure.Thm1560RowSliceImmersionProof
import RicciFlow.Bamler.Structure.Thm1560RowTransplantFamilyConvergenceChildrenPrime
import RicciFlow.Bamler.Structure.Thm1560RowDoubleWeakTransplantChildrenPrime
import RicciFlow.Bamler.Structure.Thm1560RowPointwiseOfDoubleWeakProof
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectClosed
import RicciFlow.Bamler.Structure.Thm1560KernelIdentityTranslationRoute
import RicciFlow.Bamler.Structure.Thm1560RowTransplantDisplacementPrimeProof
import RicciFlow.Bamler.Structure.Thm1560RowTransplantPinchSliceProof

/-! # Lane A closures, 30 November 2026

Assemblies only (Bamler III, arXiv:2009.03243v2, Theorem 15.50 (i), Theorem 15.60; Bamler II,
arXiv:2008.09298v2, Theorem 9.31).

* (H) `centredPastWindowLimitHeat`, (B′) `centredPastWindowCoordBound'` (the space-time bound
  `centredPastWindowCoordBound_spacetime`), the chart capture `limitRowGlueChartCapture` (a
  projection of `limitRowSliceChartCaptureAtRegular`), (G′-conv) `limitRowGlueCapture` and
  (G′) `limitRowWindowTiedCompactness'`, all with no hypotheses.
* The S1′ window node `centredPastWindowTiedLimit'` and (S1′) `centredPastTiedLimit'`, with no
  hypotheses; the `_of_chartCapture` forms keep the chart capture as a hypothesis.
* The Theorem 15.60 chain over (F2′) `Thm1560RowTransplantPinchStatement'` and
  (F3′) `Thm1560RowTransplantDisplacementStatement'` only: the transplant convergence, the
  doubly weak transplant, the row translation asymptotics and the kernel identity; then, (F3′)
  being proved (`thm1560RowTransplantDisplacement'`), over (F2′) alone (`_of_pinch`), and, (P1)
  being proved (`thm1560RowTransplantPinchSlice`), over (P2) and (P3) (`_of_pinchChildren`).
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## S1′ -/

/-- **(H) `CentredPastWindowLimitHeatStatement`, with no open children.** -/
theorem centredPastWindowLimitHeat : CentredPastWindowLimitHeatStatement.{u} E :=
  centredPastWindowLimitHeat_of_coordSup' centredWindowChartCoordSup

/-- **(B′) `CentredPastWindowCoordBoundStatement'`**, from the space-time bound. -/
theorem centredPastWindowCoordBound' : CentredPastWindowCoordBoundStatement'.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim x _ hx
  exact centredPastWindowCoordBound_spacetime hdim A X e y w T₀ L z p B δ D h Y hent φ R C
    hlim x hx

/-- **The chart capture `LimitRowGlueChartCaptureStatement`**, the last clause of
`limitRowSliceChartCaptureAtRegular`; a point of `ℛ*` is regular
(`limitRowStar_subset_regularPart`) and lies in the window. -/
theorem limitRowGlueChartCapture : LimitRowGlueChartCaptureStatement.{u} E := by
  intro _ Y Z htol φ R C hZ w M hS hI hIn hcompat Dg z hz κ hκ s p hconv
  obtain ⟨hzw, -⟩ := id hz
  obtain ⟨c, q₀, ht₀, hzc, -, -, -, -, -, -, -, -, -, hV⟩ :=
    limitRowSliceChartCaptureAtRegular htol hZ hS hI hIn hcompat Dg
      (limitRowStar_subset_regularPart hZ.2.1 hS hI hIn hcompat hz) hzw hκ hconv
  exact ⟨c, q₀, ht₀, hzc, hV⟩

/-- **(G′-conv) `LimitRowGlueCaptureStatement`, with no open children.** -/
theorem limitRowGlueCapture : LimitRowGlueCaptureStatement.{u} E :=
  limitRowGlueCapture_of_chartCapture limitRowGlueChartCapture

/-- **(G′) over the chart capture.** -/
theorem limitRowWindowTiedCompactness'_of_chartCapture
    (hcc : LimitRowGlueChartCaptureStatement.{u} E) (k : ℕ) :
    LimitRowWindowTiedCompactnessStatement'.{u} E k :=
  limitRowWindowTiedCompactness'_of_children limitRowGlueMovingPoint
    (limitRowGlueCapture_of_chartCapture hcc) k

/-- **(G′), with no open children.** -/
theorem limitRowWindowTiedCompactness' (k : ℕ) :
    LimitRowWindowTiedCompactnessStatement'.{u} E k :=
  limitRowWindowTiedCompactness'_of_chartCapture limitRowGlueChartCapture k

/-- **The S1′ window node over the chart capture.** -/
theorem centredPastWindowTiedLimit'_of_chartCapture
    (hcc : LimitRowGlueChartCaptureStatement.{u} E) :
    CentredPastWindowTiedLimitStatement.{u} E :=
  centredPastWindowTiedLimit_of_children' (limitRowWindowTiedCompactness'_of_chartCapture hcc 2)
    centredPastWindowCoordBound' centredPastWindowLocalLimit centredPastWindowLimitHeat

/-- **(S1′) over the chart capture.** -/
theorem centredPastTiedLimit'_of_chartCapture (hcc : LimitRowGlueChartCaptureStatement.{u} E) :
    CentredPastTiedLimitStatement'.{u} E :=
  centredPastTiedLimit'_of_windowChildren' (limitRowWindowTiedCompactness'_of_chartCapture hcc 2)
    centredPastWindowCoordBound' centredPastWindowLocalLimit centredPastWindowLimitHeat

/-- **The S1′ window node, with no open children.** -/
theorem centredPastWindowTiedLimit' : CentredPastWindowTiedLimitStatement.{u} E :=
  centredPastWindowTiedLimit'_of_chartCapture limitRowGlueChartCapture

/-- **(S1′) `CentredPastTiedLimitStatement'`, with no open children.** -/
theorem centredPastTiedLimit' : CentredPastTiedLimitStatement'.{u} E :=
  centredPastTiedLimit'_of_chartCapture limitRowGlueChartCapture

/-! ## Theorem 15.60 over (F2′) and (F3′) -/

/-- **The primed transplant family convergence over (F2′) and (F3′)**, (F1) being proved. -/
theorem thm1560RowTransplantFamilyConvergence'_of_pinchDisplacement
    (h2 : Thm1560RowTransplantPinchStatement'.{u} E)
    (h3 : Thm1560RowTransplantDisplacementStatement'.{u} E) :
    Thm1560RowTransplantFamilyConvergenceStatement'.{u} E :=
  thm1560RowTransplantFamilyConvergence_of_children' riemannianTransplantJacobianIdentity h2 h3

/-- **Child (b), the transplant convergence, over (F2′) and (F3′).** -/
theorem thm1560RowTransplantConvergence_of_pinchDisplacement
    (h2 : Thm1560RowTransplantPinchStatement'.{u} E)
    (h3 : Thm1560RowTransplantDisplacementStatement'.{u} E) :
    Thm1560RowTransplantConvergenceStatement.{u} E :=
  thm1560RowTransplantConvergence_of_children' limitRowLocalChartsSliceImmersion
    (thm1560RowTransplantFamilyConvergence'_of_pinchDisplacement h2 h3)

/-- **The doubly weak transplant over (F2′) and (F3′).** -/
theorem thm1560RowDoubleWeakTransplant_of_pinchDisplacement
    (h2 : Thm1560RowTransplantPinchStatement'.{u} E)
    (h3 : Thm1560RowTransplantDisplacementStatement'.{u} E) :
    Thm1560RowDoubleWeakTransplantStatement.{u} E :=
  thm1560RowDoubleWeakTransplant_of_ab' riemannianTransplantDensity'
    (thm1560RowTransplantConvergence_of_pinchDisplacement h2 h3)

/-- **The row translation asymptotics over (F2′) and (F3′).** -/
theorem thm1560RowTranslationAsymptotic_of_pinchDisplacement
    (h2 : Thm1560RowTransplantPinchStatement'.{u} E)
    (h3 : Thm1560RowTransplantDisplacementStatement'.{u} E) :
    Thm1560RowTranslationAsymptoticStatement.{u} E :=
  thm1560RowTranslationAsymptotic_of_leaves thm1560RowPointwiseOfDoubleWeak
    ricciFlowHeatTranslationDefect_closed
    (thm1560RowDoubleWeakTransplant_of_pinchDisplacement h2 h3)

/-- **Theorem 15.60 (2), the kernel identity, over (F2′) and (F3′).** -/
theorem thm1560KernelIdentity_of_pinchDisplacement
    (h2 : Thm1560RowTransplantPinchStatement'.{u} E)
    (h3 : Thm1560RowTransplantDisplacementStatement'.{u} E) :
    Thm1560KernelIdentityStatement.{u} E :=
  thm1560KernelIdentity_of_rowAsymptotic
    (thm1560RowTranslationAsymptotic_of_pinchDisplacement h2 h3)

/-! ## Theorem 15.60 over (F2′) alone, and over (P2), (P3) -/

/-- **The doubly weak transplant over (F2′)**, (F3′) being proved. -/
theorem thm1560RowDoubleWeakTransplant_of_pinch
    (h2 : Thm1560RowTransplantPinchStatement'.{u} E) :
    Thm1560RowDoubleWeakTransplantStatement.{u} E :=
  thm1560RowDoubleWeakTransplant_of_pinchDisplacement h2 thm1560RowTransplantDisplacement'

/-- **Theorem 15.60 (2), the kernel identity, over (F2′)**, (F3′) being proved. -/
theorem thm1560KernelIdentity_of_pinch (h2 : Thm1560RowTransplantPinchStatement'.{u} E) :
    Thm1560KernelIdentityStatement.{u} E :=
  thm1560KernelIdentity_of_pinchDisplacement h2 thm1560RowTransplantDisplacement'

/-- **(F2′) over (P2) and (P3)**, (P1) being proved. -/
theorem thm1560RowTransplantPinch'_of_pinchChildren
    (hJ : Thm1560RowTransplantPinchJacobianStatement.{u} E)
    (hG : Thm1560RowTransplantPinchGradientStatement.{u} E) :
    Thm1560RowTransplantPinchStatement'.{u} E :=
  thm1560RowTransplantPinch'_of_children thm1560RowTransplantPinchSlice hJ hG

/-- **The doubly weak transplant over (P2) and (P3).** -/
theorem thm1560RowDoubleWeakTransplant_of_pinchChildren
    (hJ : Thm1560RowTransplantPinchJacobianStatement.{u} E)
    (hG : Thm1560RowTransplantPinchGradientStatement.{u} E) :
    Thm1560RowDoubleWeakTransplantStatement.{u} E :=
  thm1560RowDoubleWeakTransplant_of_pinch (thm1560RowTransplantPinch'_of_pinchChildren hJ hG)

/-- **Theorem 15.60 (2), the kernel identity, over (P2) and (P3).** -/
theorem thm1560KernelIdentity_of_pinchChildren
    (hJ : Thm1560RowTransplantPinchJacobianStatement.{u} E)
    (hG : Thm1560RowTransplantPinchGradientStatement.{u} E) :
    Thm1560KernelIdentityStatement.{u} E :=
  thm1560KernelIdentity_of_pinch (thm1560RowTransplantPinch'_of_pinchChildren hJ hG)

end RicciFlow.Bamler.Structure

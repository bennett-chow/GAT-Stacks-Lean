/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStarClosed
import RicciFlow.Bamler.Structure.Thm1560RegularBeforePoleProof
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffProof
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof
import RicciFlow.Bamler.Structure.Thm1560RicciFlatAssembly
import RicciFlow.Bamler.Structure.Thm1560KernelIdentityLocalCharts
import RicciFlow.Bamler.Structure.Thm1560RicciFlatLocalCharts
import RicciFlow.Bamler.Structure.Thm1560LimitGaussianGoodProof
import RicciFlow.Bamler.Structure.Thm1560RegularKernelApproxProof

/-! # Theorem 15.60 consumers of `ℛ ⊆ ℛ*` over the small-scale lower bound

Add-only siblings of the Theorem 15.60 assemblies that took `ℛ ⊆ ℛ*` on limit rows
(`LimitRowRegularStarStatement`) as a hypothesis. Each discharges it by
`limitRowRegularStar_of_lowerBound` (Bamler III, arXiv:2009.03243v2, Theorem 15.45(c)′ and
l.5017, the `Δ = 1` route), leaving the primed small-scale Nash lower bound
`NashSmallScaleLowerBoundStatement'` in its place. The statements proved are unchanged.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `thm1560RegularBeforePole` over the small-scale lower bound. -/
theorem thm1560RegularBeforePole_of_lowerBound
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560RegularBeforePoleStatement.{u} E :=
  thm1560RegularBeforePole (hstar := limitRowRegularStar_of_lowerBound E hlow)

/-- `thm1560RegularKernelApprox_of_regularStar` over the small-scale lower bound. -/
theorem thm1560RegularKernelApprox_of_lowerBound
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560RegularKernelApproxStatement.{u} E :=
  thm1560RegularKernelApprox_of_regularStar (hstar := limitRowRegularStar_of_lowerBound E hlow)

/-- `thm1560LimitCutoff_of_children` over the small-scale lower bound. -/
theorem thm1560LimitCutoff_of_lowerBound {n Δ : ℕ}
    (hrad : Thm1560LimitRadiusStatement.{u} E n Δ)
    (hsm : Thm1560CutoffSmoothingStatement.{u})
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560LimitCutoffStatement.{u} E n Δ :=
  thm1560LimitCutoff_of_children (hrad := hrad) (hsm := hsm)
    (htop := thm1560RegularBeforePole_of_lowerBound hlow)
    (hstar := limitRowRegularStar_of_lowerBound E hlow)

/-- `thm1560WindowNull_of_thm1528` over the small-scale lower bound. -/
theorem thm1560WindowNull_of_lowerBound {n Δ : ℕ} (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560WindowNullStatement.{u} E n Δ :=
  thm1560WindowNull_of_thm1528 (hcov := hcov) (hsel := hsel)
    (hstar := limitRowRegularStar_of_lowerBound E hlow)

/-- `thm1560LocalSurvival_of_leaves_delta'` over the small-scale lower bound. -/
theorem thm1560LocalSurvival_of_lowerBound {n Δ : ℕ}
    (hrad : Thm1560WindowRadiusStatement.{u} E) (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560LocalSurvivalStatement.{u} E n Δ :=
  thm1560LocalSurvival_of_leaves_delta' (hrad := hrad) (hcov := hcov) (hsel := hsel)
    (hstar := limitRowRegularStar_of_lowerBound E hlow)

/-- `thm1560RicciFlat_of_glue_star` over the small-scale lower bound. -/
theorem thm1560RicciFlat_of_glue_lowerBound (hglue : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560RicciFlatStatement.{u} E :=
  thm1560RicciFlat_of_glue_star (hglue := hglue)
    (hstar := limitRowRegularStar_of_lowerBound E hlow)

/-- `thm1560RicciFlat_of_localCharts_star` over the small-scale lower bound. -/
theorem thm1560RicciFlat_of_localCharts_lowerBound
    (hlc : LimitRowLocalChartsAlongStatement.{u} E)
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560RicciFlatStatement.{u} E :=
  thm1560RicciFlat_of_localCharts_star (hlc := hlc)
    (hstar := limitRowRegularStar_of_lowerBound E hlow)

/-- `thm1560KernelIdentity_of_localCharts` over the small-scale lower bound. -/
theorem thm1560KernelIdentity_of_localCharts_lowerBound
    (hlc : LimitRowLocalChartsAlongStatement.{u} E)
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E)
    (hW : Thm1560KernelWeakLeftChartStatement.{u} E) :
    Thm1560KernelIdentityStatement.{u} E :=
  thm1560KernelIdentity_of_localCharts (hlc := hlc)
    (hstar := limitRowRegularStar_of_lowerBound E hlow) (hW := hW)

/-- `thm1560LimitGaussianUpper_of_goodStar` over the small-scale lower bound. -/
theorem thm1560LimitGaussianUpper_of_goodLowerBound
    (hrow : LimitRowSlabGaussianStatement.{u} E)
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E)
    (hW : Thm1560KernelTransportGoodStatement.{u} E)
    (hN : Thm1560RowNashFloorStatement.{u} E)
    (hconc : Thm1560ChartKernelConcentrationStatement.{u} E) :
    Thm1560LimitGaussianUpperStatement.{u} E :=
  thm1560LimitGaussianUpper_of_goodStar (hrow := hrow)
    (hstar := limitRowRegularStar_of_lowerBound E hlow) (hW := hW) (hN := hN) (hconc := hconc)

/-- `thm1560LimitGaussianUpperPStar_of_goodStar` over the small-scale lower bound. -/
theorem thm1560LimitGaussianUpperPStar_of_goodLowerBound
    (hrow : LimitRowSlabGaussianStatement.{u} E)
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E)
    (hW : Thm1560KernelTransportGoodStatement.{u} E)
    (hN : Thm1560RowNashFloorPStarStatement.{u} E)
    (hconc : Thm1560ChartKernelConcentrationStatement.{u} E) :
    Thm1560LimitGaussianUpperPStarStatement.{u} E :=
  thm1560LimitGaussianUpperPStar_of_goodStar (hrow := hrow)
    (hstar := limitRowRegularStar_of_lowerBound E hlow) (hW := hW) (hN := hN) (hconc := hconc)

end RicciFlow.Bamler.Structure

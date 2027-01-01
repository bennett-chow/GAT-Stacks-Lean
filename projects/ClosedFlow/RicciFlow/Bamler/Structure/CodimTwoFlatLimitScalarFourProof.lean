/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop161General
import RicciFlow.Bamler.Structure.HamiltonChartAssembly
import RicciFlow.Bamler.Structure.LimitRowRegularStarClosed
import RicciFlow.Bamler.Structure.ChartKernelGaussianUniverseProof
import RicciFlow.Bamler.Structure.ChartKernelPointwiseGaussianMain
import RicciFlow.Bamler.Structure.ChartBlowupCompactness
import RicciFlow.Bamler.Structure.SmallBallGaussianVolume
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMass
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue
import RicciFlow.Bamler.Structure.LimitRowGlueAlongDim
import RicciFlow.Bamler.Structure.LimitRowGlueCore

/-! # The flat-limit scalar step of Prop 16.1 (`hFlatG`) over its current frontier

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(Proposition 16.1, TeX l.5862), Claim `Cl_eps_static` (l.5900) and its limit step
(l.5910–5914): along bad rows with tolerances `→ 0`, the scalar curvature averaged against the
pole kernel over `[T - 2θ, T - θ]` tends to zero. The source passes to the `𝔽`-limit
(l.5887–5892), uses `ν^∞(𝒮) = 0` (l.5893–5894), the smooth convergence on `ℛ` (l.5895) and
the flatness of `ℛ` from `Thm_limit_from_strong_splitting` (l.5896–5897).

This file recomposes `codimTwoFlatLimitScalarGen_open` (`Prop161General.lean`) with every input
that has since been proved discharged:

* `ν(𝒮) = 0` and the kernel tail (`codimTwoFlatLimitScalarGen_of_smooth_flat`);
* Theorem 15.50, slice form (`limitFromStrongSplitting`, `HamiltonChartAssembly.lean`), which
  replaces the Euclidean parabolic interior and Hamilton tensor inputs of the old frontier;
* `ℛ ⊆ ℛ*` is taken as `LimitRowRegularStarStatement E` directly (it is all that
  `LimitRowWindowNashTransferStatement` was used for), and at `ℝ⁴` it is discharged by Lane B's
  `limitRowRegularStar_of_chartKernelNashLocalU` over the Gaussian core, which rests on
  `ChartBlowupRescaledControlStatement` alone (`SmallBallGaussianVolume` is proved).

**Cycle check.** `ℛ ⊆ ℛ*` enters only through `LimitRowRegularStarStatement E`, proved over
`NashSmallScaleLowerBoundStatement'` (`Thm_NN_in_limit` (c), l.5256, whose null condition
`eq_dnu_SS_0_condition` is a hypothesis of the statement) and the proved cover child
`limitRowWindowStarSpaceTimeCoverGood`, which uses the `Δ = 1` cover. The lower bound is
discharged by a purely local Gaussian blow-up statement on smooth Ricci flows. None of these
binders mentions `CanonicalSplittingRegularity n 2`, Prop 16.1 or Cor 17.2.

Open children of the headline `codimTwoFlatLimitScalarFour_of_along_rescaledControl`:

* `LimitRowSmoothConvergenceAlongStatement (EuclideanSpace ℝ (Fin 4))` (Bamler II,
  Theorem 9.31 along the rows; l.5895);
* `ChartBlowupRescaledControlStatement` (local parabolic rescaling at a regular point).

`codimTwoFlatLimitScalarFour_of_glueChildren` splits the first into Lane B's glue children.
Composition only.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The flat-limit scalar step over Theorem 9.31 along the rows and `ℛ ⊆ ℛ*`**, in every
dimension `n ≥ 2` (Prop 16.1, Claim `Cl_eps_static`, limit step l.5910–5914). Theorem 15.50,
the flatness of split charts, `ν(𝒮) = 0` and the kernel tail are proved. -/
theorem codimTwoFlatLimitScalarGen_of_along_star {n : ℕ} (hn : 2 ≤ n)
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E) :
    CodimTwoFlatLimitScalarStatementGen.{u} E n := by
  intro hdim
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact codimTwoFlatLimitScalarGen_of_smooth_flat
    (regularPartSmoothConvergence_of_capture (regularScaleScalarCapture_of_along hA)
      (regularPartCompactCapture_of_along hA hstar))
    (codimTwoLimitRegularFlatGen_of_limitFromStrongSplitting'
      (regularChartSliceConvergence'_of_engine
        (limitRowSliceEngine_of_children limitRowChartTimesNhd hstar
          (limitRowSmoothSetSlice_of_along hA)))
      (limitFromStrongSplitting (by omega)) splitFlatness) hdim

/-- `ℛ ⊆ ℛ*` on limit rows over the rescaled chart control alone (Lane B's
`limitRowRegularStar_of_chartKernelNashLocalU` over Lane C's Gaussian core). -/
theorem limitRowRegularStar_of_rescaledControl (hR : ChartBlowupRescaledControlStatement.{u}) :
    LimitRowRegularStarStatement.{u} E :=
  limitRowRegularStar_of_chartKernelNashLocalU E
    (chartKernelNashLocalU_of_children
      (chartKernelPointwiseGaussianU_of_children (chartBlowupCompactness_of_rescaledControl hR))
      smallBallGaussianVolumeU)

/-- **`hFlatG` at `ℝ⁴` over its two current open children**: Theorem 9.31 along the rows and
the rescaled chart control of the Gaussian core. -/
theorem codimTwoFlatLimitScalarFour_of_along_rescaledControl
    (hA : LimitRowSmoothConvergenceAlongStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hR : ChartBlowupRescaledControlStatement.{0}) :
    CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4 :=
  codimTwoFlatLimitScalarGen_of_along_star (by norm_num) hA
    (limitRowRegularStar_of_rescaledControl hR)

/-- Theorem 9.31 along the rows over Lane B's glue children: the eventual glued maps, the radius
and kernel floors of the glued maps, the whole-sequence principle and the row-to-limit capture
(clause (C)). The dimension, topology, density convergence and mass capture are proved. -/
theorem limitRowSmoothConvergenceAlong_of_glueChildren
    (hev : LimitRowGlueEventualStatement.{u} E)
    (hrad : LimitRowGlueRadiusFloorStatement.{u} E)
    (hfloor : LimitRowGlueDensityFloorStatement.{u} E)
    (hwhole : LimitRowSpacetimeWholeSequenceStatement.{u} E)
    (hcap : LimitRowAlongCaptureStatement.{u} E) :
    LimitRowSmoothConvergenceAlongStatement.{u} E :=
  limitRowSmoothConvergenceAlong_of_children
    (limitRowSliceAlong_of_spacetime
      (limitRowSpacetimeAlong_of_children
        (limitRowSpacetimeGlueAlong_of_maps
          (limitRowSpacetimeGlueMaps_of_core (limitRowGlueMapsCore_of_eventual hev) hrad hfloor))
        hwhole)
      limitRowSpacetimeMassCapture)
    hcap

/-- **`hFlatG` at `ℝ⁴` over the glue children and the rescaled chart control.** -/
theorem codimTwoFlatLimitScalarFour_of_glueChildren
    (hev : LimitRowGlueEventualStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hrad : LimitRowGlueRadiusFloorStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hfloor : LimitRowGlueDensityFloorStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hwhole : LimitRowSpacetimeWholeSequenceStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hcap : LimitRowAlongCaptureStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hR : ChartBlowupRescaledControlStatement.{0}) :
    CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4 :=
  codimTwoFlatLimitScalarFour_of_along_rescaledControl
    (limitRowSmoothConvergenceAlong_of_glueChildren hev hrad hfloor hwhole hcap) hR

end RicciFlow.Bamler.Structure

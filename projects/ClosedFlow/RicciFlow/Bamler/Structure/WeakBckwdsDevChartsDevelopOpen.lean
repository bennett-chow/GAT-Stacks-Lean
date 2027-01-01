/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildrenProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevEuclidPullbackHigherDerivProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabOpen

/-! # The charts-develop child over (3A) and (3B)

Bamler III, arXiv:2009.03243v2, proof of `Lem_weak_bckwds_pseudo`, lines 7293–7296. The
pullback derivative bound (3E) is closed with no hypotheses from the proved higher-order child
`weakBckwdsDevEuclidPullbackHigherDerivBound` (E2′). `weakBckwdsDevChartsDevelop_of_slab_evolved`
states `WeakBckwdsDevChartsDevelopStatement` over (3A) and (3B), and
`weakBckwdsDevChartsDevelop_of_slabChildren` over (3B) and the four open children of (3A); both
are conditional on their hypotheses. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

/-- **(3E), the pullback derivative bound**, proved with no hypotheses. -/
theorem weakBckwdsDevPullbackDerivBound : WeakBckwdsDevPullbackDerivBoundStatement.{u} :=
  weakBckwdsDevPullbackDerivBound_of_higher weakBckwdsDevEuclidPullbackHigherDerivBound

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The charts-develop child over (3A) and (3B)** ((3C) and (3E) filled). -/
theorem weakBckwdsDevChartsDevelop_of_slab_evolved
    (hA : WeakBckwdsDevForwardSlabStatement.{u} E)
    (hB : WeakBckwdsDevEvolvedChartsStatement.{u} E) :
    WeakBckwdsDevChartsDevelopStatement.{u} E :=
  weakBckwdsDevChartsDevelop_of_open hA hB weakBckwdsDevEuclidPullbackHigherDerivBound

/-- **The charts-develop child over (3B) and the four open children of (3A).** -/
theorem weakBckwdsDevChartsDevelop_of_slabChildren
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hb1 : WeakBckwdsDevSliceRadiusFloorPosQStatement.{u} E)
    (hb2 : WeakBckwdsDevRadialBandInvariantStatement.{u} E)
    (hband : WeakBckwdsDevCaptureHitBandStatement.{u} E)
    (hB : WeakBckwdsDevEvolvedChartsStatement.{u} E) :
    WeakBckwdsDevChartsDevelopStatement.{u} E :=
  weakBckwdsDevChartsDevelop_of_slab_evolved (weakBckwdsDevForwardSlab_of_open hK hb1 hb2 hband) hB

end RicciFlow.Bamler.Structure

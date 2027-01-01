/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OrbifoldNormalisationComparisonProof
import RicciFlow.Bamler.Structure.OrbifoldChartCoverProof
import RicciFlow.Bamler.Structure.OrbifoldChartLipschitzProof
import RicciFlow.Bamler.Structure.OrbifoldChartShortChainProof
import RicciFlow.Bamler.Structure.OrbifoldChartUniformLiftProof
import RicciFlow.Bamler.Structure.SingularRegularAlmostFlatSplit
import RicciFlow.Bamler.Structure.Box218ConeAlmostFlatVertexSplit

/-! # (F-1o) closed, and box 2.18(e) `hflat` over (R1) and `hrigid` (job J512)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.46 (l.1144–1149). Composition
only; no new mathematics.

* (Fo-2) `OrbifoldChartQuotientDistStatement` from (Q-1) `orbifoldChartLipschitz`, (Q-2a)
  `orbifoldChartOpen` and (Q-2b) `orbifoldChartLift_of_uniformLift orbifoldChartUniformLift`.
* (F-1o) `IsolatedOrbifoldAlmostFlatStatement` from (Fo-1) `orbifoldLinearNormalisation`,
  (Fo-2) above, (Fo-3) `riemannianNearOriginComparison`, (Fo-4) `orbifoldChartCover`.
* `Box218FlatOfScalarZeroStatement` (`hflat`) over (R1) `Box218ScalarNonnegStatement` and
  `hrigid` `Box218ConeOfScalarZeroStatement` alone, with (F-1r) `singularRegularAlmostFlat`,
  (F-1o) above and (F-2) `metricConeAlmostFlatVertex` discharged; and the same over (R1) and the
  open children (R2), (R5), (R6a), (R6b) of `hrigid`.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **(Fo-2) `OrbifoldChartQuotientDistStatement` PROVED**: (Q-1) `orbifoldChartLipschitz`,
(Q-2a) `orbifoldChartOpen` and (Q-2b) over (L-2) `orbifoldChartUniformLift`. -/
theorem orbifoldChartQuotientDist : OrbifoldChartQuotientDistStatement :=
  orbifoldChartQuotientDist_of_lip_lift orbifoldChartLipschitz
    (orbifoldChartLift_of_uniformLift orbifoldChartUniformLift)

/-- **(F-1o) `IsolatedOrbifoldAlmostFlatStatement` PROVED**: (Fo-1), (Fo-2), (Fo-3), (Fo-4)
are proved. -/
theorem isolatedOrbifoldAlmostFlat : IsolatedOrbifoldAlmostFlatStatement :=
  isolatedOrbifoldAlmostFlat_of_children orbifoldLinearNormalisation orbifoldChartQuotientDist
    riemannianNearOriginComparison orbifoldChartCover

/-- **`Box218FlatOfScalarZeroStatement` (`hflat`) over (R1) and `hrigid` alone**: the
metric-geometry children (F-1r), (F-1o), (F-2) are proved. -/
theorem box218FlatOfScalarZero_of_nonneg_rigid (hnonneg : Box218ScalarNonnegStatement)
    (hrigid : Box218ConeOfScalarZeroStatement) : Box218FlatOfScalarZeroStatement :=
  box218FlatOfScalarZero_of_children hnonneg hrigid singularRegularAlmostFlat
    isolatedOrbifoldAlmostFlat metricConeAlmostFlatVertex

/-- **`Box218FlatOfScalarZeroStatement` (`hflat`)** over (R1) and the open children (R2), (R5),
(R6a), (R6b) of `hrigid`; (R3), (R4), (F-1r), (F-1o), (F-2) are proved. -/
theorem box218FlatOfScalarZero_of_nonneg_rigidChildren (hnonneg : Box218ScalarNonnegStatement)
    (hpot : Box218ShrinkerPotentialStatement) (hrad : Box218ConeRadialPotentialStatement)
    (hdil : Box218ConeDilationStatement) (hconeD : Box218ConeOfDilationStatement) :
    Box218FlatOfScalarZeroStatement :=
  box218FlatOfScalarZero_of_openChildren hnonneg hpot hrad hdil hconeD singularRegularAlmostFlat
    isolatedOrbifoldAlmostFlat metricConeAlmostFlatVertex

end RicciFlow.Bamler.Structure

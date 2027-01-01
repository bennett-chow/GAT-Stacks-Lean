module

public import GenericTypeI.Criterion.Defs
public import GenericTypeI.Criterion.Eternal
public import GenericTypeI.Criterion.Cylinder
public import GenericTypeI.Criterion.Transport
public import GenericTypeI.Criterion.Extraction

/-!
# The two exclusions of the alternative limit geometries

This module collects the two exclusions used by the proof of Theorem `thm:criterion`(1)
(`paper/generic-type-i.tex`, lines 400-406):

* `GenericTypeI.no_compact_eternal_ancientKappa` (`Criterion/Eternal.lean`): an eternal flow
  whose ancient part is a three-dimensional `κ`-solution cannot live on a closed manifold;
* `GenericTypeI.shrinkingCylinder_eternal_exclusion` and
  `GenericTypeI.shrinkingCylinder_model_exclusion` (`Criterion/Cylinder.lean`): an eternal
  complete bounded-curvature flow cannot agree at time zero with a shrinking cylinder model.

`no_eternal_of_model_isometry` transports an eternal flow along an isometry onto a model, which
is how the exclusions are applied to the limit of the rescaled flows.  `Criterion/Transport.lean`
transports comparison witnesses across `Φ : E3 ≃ₘ N`, and `Criterion/Extraction.lean` contains
the sound assembly: `EternalLimit` on an arbitrary limit manifold, `EternalLimit.not_compactSpace`,
`EternalLimit.bryant_isometry`, `bryantLimitAlong_of_limitN`, and the conditional endpoint
`thmCriterionPart1_of_eternalExtraction`.  There is no unconditional endpoint: the extraction
hypothesis is unproved.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Criterion (E3 I3)

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

universe u

attribute [local instance] EternalLimit.topology EternalLimit.charted EternalLimit.smooth
  EternalLimit.sigmaCompact EternalLimit.t2 EternalLimit.connected
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- The forward direction of Theorem `thm:criterion`(1) is unconditional
(`Part1.hasTypeIISingularity_of_hasBryantBlowUp`), and the converse follows from the extraction
hypothesis via `Extraction.hasBryantBlowUp_of_hasTypeIISingularity_extraction`.  Hence the
equivalence for every initial metric. -/
theorem hasTypeIISingularity_iff_hasBryantBlowUp_of_extraction (hEx : eternalExtraction.{u})
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] (g0 : SmoothRiemannianMetric I3 M) :
    HasBryantBlowUp g0 ↔ HasTypeIISingularity g0 :=
  hasTypeIISingularity_iff_hasBryantBlowUp_extraction hEx g0

/-- Theorem `thm:criterion`(1) (`paper/generic-type-i.tex`, line 335) from the extraction on an
arbitrary limit manifold.  **This is a conditional theorem**: the hypothesis `hEx` is the
Shi/Hamilton/Perelman extraction, which is not proved in this development. -/
theorem thmCriterionPart1_of_eternalExtraction (hEx : eternalExtraction.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M] :
    ThmCriterionPart1Statement M := by
  unfold ThmCriterionPart1Statement
  intro g
  exact hasTypeIISingularity_iff_hasBryantBlowUp_extraction hEx g.toMetric

end GenericTypeI

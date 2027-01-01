/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChart
import RicciFlow.Bamler.MetricFlow.RestrictionTopology
/-! # Lifting regular charts through an open time restriction

The existing natural-topology homeomorphism supplies the ambient open embedding.
All geometric and PDE fields of the original chart remain unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace Bamler.MetricFlow.RegularChart
variable {I J : Set ℝ} {F : MetricFlow.{u} I} {hJI : J ⊆ I}

/-- A chart in an open, left-accumulating time restriction is an ambient chart. -/
def liftTimeRestrictionOfLeftAccumulation (c : (F.restrict hJI).RegularChart)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) : F.RegularChart where
  dim := c.dim
  Carrier := c.Carrier
  times := c.times
  ordConnected_times := c.ordConnected_times
  times_subset := c.times_subset.trans hJI
  metric := c.metric
  isRicciFlowOn := c.isRicciFlowOn
  slice := c.slice
  isOpenEmbedding :=
    ((hopen.preimage
      (F.continuous_time.subtype_mk fun x => x.time.property)).isOpenEmbedding_subtypeVal.comp
        (F.restrictSpaceTimeHomeomorph hJI hleft).isOpenEmbedding).comp
        c.isOpenEmbedding_toSpaceTime
  localIsometry := c.localIsometry
  heat := c.heat
  conjugate := c.conjugate

/-- The lifted spacetime map is exactly the original time-restriction inclusion. -/
theorem liftTimeRestrictionOfLeftAccumulation_toSpaceTime
    (c : (F.restrict hJI).RegularChart)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) (p : c.Carrier × c.times) :
    (c.liftTimeRestrictionOfLeftAccumulation hopen hleft).toSpaceTime p =
      (F.restrictSpaceTimeEquiv hJI (c.toSpaceTime p)).val := rfl

end Bamler.MetricFlow.RegularChart

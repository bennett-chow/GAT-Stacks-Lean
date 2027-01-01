/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Construction
public import Smoothability.Topology.PuncturedCover
public import Smoothability.Topology.TopFundamentalClass
public import TauCeti.Topology.Homotopy.PuncturedStarConvex

/-! # The actual topology and H² of the chosen connected sum -/

public section

noncomputable section

open Set Topology ContinuousMap DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.ChartConnectedSum

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

/-- The geometric overlap in the chosen sum has the actual homotopy type of S³. -/
def overlapSphereHomotopyEquiv :
    ↥(range (left f hf g hg) ∩ range (right f hf g hg)) ≃ₕ Metric.sphere (0 : Model4) 1 :=
  (overlapHomeomorph f hf g hg).toHomotopyEquiv.trans
    (TauCeti.complSingletonHomotopyEquivSphere (0 : Model4))

variable [SimplyConnectedSpace M] [SimplyConnectedSpace N]

/-- Puncturing and van Kampen prove simple connectivity of the actual chosen sum. -/
instance simplyConnectedSpace : SimplyConnectedSpace (ChartConnectedSum f hf g hg) :=
  simplyConnectedSpace_of_puncturedCover (f 0) (g 0)
    (isOpenEmbedding_left f hf g hg).isOpen_range
    (isOpenEmbedding_right f hf g hg).isOpen_range
    (range_left_union_range_right f hf g hg)
    (OpenGluing.leftHomeomorph _) (OpenGluing.rightHomeomorph _)
    (overlapSphereHomotopyEquiv f hf g hg)

/-- The integral H² module of the actual chosen sum, with its natural restriction maps. -/
@[expose] def integralH2Equiv :
    IntegralH2 (ChartConnectedSum f hf g hg) ≃ₗ[ℤ] (IntegralH2 M × IntegralH2 N) :=
  integralH2PuncturedCoverEquiv (f 0) (g 0)
    (isOpenEmbedding_left f hf g hg).isOpen_range
    (isOpenEmbedding_right f hf g hg).isOpen_range
    (range_left_union_range_right f hf g hg)
    (OpenGluing.leftHomeomorph _) (OpenGluing.rightHomeomorph _)
    (overlapSphereHomotopyEquiv f hf g hg)

omit [T2Space M] [T2Space N] in
/-- The first component commutes with the actual inclusion of the punctured input. -/
theorem integralH2Equiv_left (a : IntegralH2 (ChartConnectedSum f hf g hg)) :
    integralSingularCohomologyMap 2 (singularSubspaceInclusion ({f 0}ᶜ : Set M))
        (integralH2Equiv f hf g hg a).1 =
      integralSingularCohomologyMap 2 (left f hf g hg) a := by
  exact integralH2PuncturedCoverEquiv_left (f 0) (g 0) _ _ _ _ _ _ a

omit [T2Space M] [T2Space N] in
/-- The second component commutes with the actual inclusion of the punctured input. -/
theorem integralH2Equiv_right (a : IntegralH2 (ChartConnectedSum f hf g hg)) :
    integralSingularCohomologyMap 2 (singularSubspaceInclusion ({g 0}ᶜ : Set N))
        (integralH2Equiv f hf g hg a).2 =
      integralSingularCohomologyMap 2 (right f hf g hg) a := by
  exact integralH2PuncturedCoverEquiv_right (f 0) (g 0) _ _ _ _ _ _ a

/-- The closed chosen sum admits an actual local-generator integral fundamental class. -/
theorem exists_fundamentalClass [CompactSpace M] [CompactSpace N] :
    ∃ u : integralSingularHomology 4 (ChartConnectedSum f hf g hg), IsFundamentalClass4 u :=
  exists_fundamentalClass4 (ChartConnectedSum f hf g hg)

end Smoothability.ChartConnectedSum

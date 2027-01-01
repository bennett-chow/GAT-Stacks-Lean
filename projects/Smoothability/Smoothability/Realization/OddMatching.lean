/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.UnitDiagonalMatching
public import Smoothability.Topology.OddIntersectionClassification

/-! # Smooth realization of odd actual intersection pairings -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open scoped Manifold ContDiff

namespace Smoothability.Realization

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- Every odd indefinite actual intersection pairing has an actual smooth
closed simply connected realization, at every signature. This gives a pairing
isometry; passing to a smoothing of the input still requires KS and Freedman. -/
theorem exists_closed_smooth_matching_odd_indefinite
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hI : ¬IsDefinite (intersectionForm u))
    (hodd : ¬∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    ∃ (N : Type) (t : TopologicalSpace N), letI := t;
      ∃ cs : ChartedSpace Model4 N, letI := cs;
        CompactSpace N ∧ T2Space N ∧ SimplyConnectedSpace N ∧ IsManifold (𝓡 4) ∞ N ∧
        ∃ v : integralSingularHomology 4 N, IsFundamentalClass4 v ∧
          Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm v)) := by
  obtain ⟨e⟩ := intersectionForm_signedDiagonal_of_odd_indefinite u hu hI hodd
  obtain ⟨N, t, cs, hC, hT, hSC, hS, v, hv, ⟨f⟩⟩ :=
    exists_closed_smooth_signedDiagonal (intersectionLattice u hu).sigPos
      (intersectionLattice u hu).sigNeg
  let := t
  let := cs
  exact ⟨N, t, cs, hC, hT, hSC, hS, v, hv, ⟨e.symm.trans f.symm⟩⟩

/-- An odd actual intersection pairing is smoothly realizable whenever its
definite case is signed standard. The geometric realization uses only CP² and
its opposite orientation, independently of the even lattice and Kummer theories. -/
theorem exists_closed_smooth_matching_odd
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hodd : ¬∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (hdef : IsDefinite (intersectionForm u) → IsSignedStandard (intersectionForm u)) :
    ∃ (N : Type) (t : TopologicalSpace N), letI := t;
      ∃ cs : ChartedSpace Model4 N, letI := cs;
        CompactSpace N ∧ T2Space N ∧ SimplyConnectedSpace N ∧ IsManifold (𝓡 4) ∞ N ∧
        ∃ v : integralSingularHomology 4 N, IsFundamentalClass4 v ∧
          Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm v)) := by
  by_cases hI : IsDefinite (intersectionForm u)
  · obtain ⟨N, t, cs, hC, hT, hSC, hS, v, hv, ⟨e⟩⟩ :=
      exists_closed_smooth_realizing_signedStandard (intersectionForm u) (hdef hI)
    let := t
    let := cs
    exact ⟨N, t, cs, hC, hT, hSC, hS, v, hv, ⟨e.symm⟩⟩
  · exact exists_closed_smooth_matching_odd_indefinite u hu hI hodd

end Smoothability.Realization

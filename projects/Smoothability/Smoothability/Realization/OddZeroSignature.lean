/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.BalancedOdd
public import Smoothability.Topology.OddIntersectionClassification

/-! # Smooth odd zero-signature pairing realization without the even classification -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Realization

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- Every odd zero-signature actual intersection pairing of a closed simply connected
TOP four-manifold has an actual smooth closed simply connected realization.
This is a pairing realization; smoothing the input still requires KS and Freedman. -/
theorem exists_closed_smooth_matching_odd_zero_signature
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hE : ¬∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (hs : intersectionSignature u hu = 0) :
    ∃ (N : Type) (t : TopologicalSpace N), letI := t;
      ∃ cs : ChartedSpace Model4 N, letI := cs;
        CompactSpace N ∧ T2Space N ∧ SimplyConnectedSpace N ∧ IsManifold (𝓡 4) ∞ N ∧
        ∃ v : integralSingularHomology 4 N, IsFundamentalClass4 v ∧
          Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm v)) := by
  let n := (intersectionLattice u hu).sigPos
  have hr : Module.finrank ℤ (IntegralH2 M) = 2 * n := by
    have h := integralH2_finrank_eq_inertia_sum u hu
    change ((intersectionLattice u hu).sigPos : ℤ) - (intersectionLattice u hu).sigNeg = 0 at hs
    dsimp only [n]
    omega
  have hn : 0 < n := by
    by_contra h
    have hzero : Module.finrank ℤ (IntegralH2 M) = 0 := by omega
    let := integralH2_finite u hu
    let := integralH2_free u hu
    let : Subsingleton (IntegralH2 M) := (Module.finrank_eq_zero_iff_of_free ℤ _).mp hzero
    apply hE
    intro a
    rw [show a = 0 from Subsingleton.elim _ _]
    simp
  obtain ⟨N, t, cs, hC, hT, hSC, hS, hNr, hForm⟩ :=
    exists_closed_smooth_balanced_odd (n - 1)
  let := t
  let := cs
  let := hC
  let := hT
  let := hSC
  obtain ⟨v, hv⟩ := exists_fundamentalClass4 N
  obtain ⟨hNs, hNE⟩ := hForm v hv
  refine ⟨N, t, cs, hC, hT, hSC, hS, v, hv, ?_⟩
  apply intersectionForm_isometry_of_odd_indefinite u hu v hv
    (not_isDefinite_of_intersectionSignature_eq_zero u hu (by omega) hs)
    (not_isDefinite_of_intersectionSignature_eq_zero v hv (by omega) hNs) hE hNE
  · omega
  · exact hs.trans hNs.symm


end Smoothability.Realization

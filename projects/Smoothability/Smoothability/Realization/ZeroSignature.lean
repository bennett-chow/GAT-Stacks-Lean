/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.HyperbolicSums
public import Smoothability.Realization.OddZeroSignature
public import Smoothability.Topology.IntersectionClassification

/-! # Smooth realization of actual intersection forms with zero signature -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Realization

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- An even zero-signature intersection form of an actual closed simply connected
TOP four-manifold is realized by an actual smooth closed simply connected
four-manifold. This gives an integral pairing isometry, not a homeomorphism;
Kirby--Siebenmann and Freedman remain separate obligations. -/
theorem exists_closed_smooth_matching_even_zero_signature
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hE : ∀ a : IntegralH2 M, Even (intersectionForm u a a))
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
  obtain ⟨N, t, cs, hC, hT, hSC, hS, hNr, hNa, v, hv, _, hNE⟩ :=
    exists_closed_smooth_hyperbolic_invariants n
  let := t
  let := cs
  let := hC
  let := hT
  let := hSC
  have hNs : intersectionSignature v hv = 0 := by
    rw [absoluteIntersectionSignature_eq v hv] at hNa
    exact Int.natAbs_eq_zero.mp hNa
  refine ⟨N, t, cs, hC, hT, hSC, hS, v, hv, ?_⟩
  by_cases hn : n = 0
  · let := integralH2_finite u hu
    let := integralH2_free u hu
    let := integralH2_finite v hv
    let := integralH2_free v hv
    let : Subsingleton (IntegralH2 M) := (Module.finrank_eq_zero_iff_of_free ℤ _).mp (by
      simpa only [hn, mul_zero] using hr)
    let : Subsingleton (IntegralH2 N) := (Module.finrank_eq_zero_iff_of_free ℤ _).mp (by
      simpa only [hn, mul_zero] using hNr)
    refine ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton _ _, map_app' := ?_ }⟩
    intro a b
    rw [show a = 0 from Subsingleton.elim _ _]
    simp
  · apply (intersectionForm_isometry_iff_of_indefinite u hu v hv
      (not_isDefinite_of_intersectionSignature_eq_zero u hu (by omega) hs)
      (not_isDefinite_of_intersectionSignature_eq_zero v hv (by omega) hNs)).mpr
    exact ⟨hr.trans hNr.symm, hs.trans hNs.symm, iff_of_true hE hNE⟩

/-- Every zero-signature actual intersection pairing of a closed simply connected
TOP four-manifold has an actual smooth closed simply connected realization.
This is a pairing realization; smoothing the input still requires KS and Freedman. -/
theorem exists_closed_smooth_matching_zero_signature
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hs : intersectionSignature u hu = 0) :
    ∃ (N : Type) (t : TopologicalSpace N), letI := t;
      ∃ cs : ChartedSpace Model4 N, letI := cs;
        CompactSpace N ∧ T2Space N ∧ SimplyConnectedSpace N ∧ IsManifold (𝓡 4) ∞ N ∧
        ∃ v : integralSingularHomology 4 N, IsFundamentalClass4 v ∧
          Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm v)) := by
  by_cases hE : ∀ a : IntegralH2 M, Even (intersectionForm u a a)
  · exact exists_closed_smooth_matching_even_zero_signature u hu hE hs
  · exact exists_closed_smooth_matching_odd_zero_signature u hu hE hs

end Smoothability.Realization

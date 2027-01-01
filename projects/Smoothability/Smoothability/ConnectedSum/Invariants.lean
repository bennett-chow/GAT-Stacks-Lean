/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Intersection
public import Smoothability.Topology.UnorientedInvariants

/-! # Rank, parity and signature of the actual chosen connected sum -/

public section
noncomputable section

open Topology DifferentialGeometry.Topology IndexTheory.Donaldson
open TauCeti.IntegralLattice

namespace Smoothability.ChartConnectedSum

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

/-- The actual second integral cohomology rank adds under chosen connected sum. -/
theorem integralH2_finrank :
    Module.finrank ℤ (IntegralH2 (ChartConnectedSum f hf g hg)) =
      Module.finrank ℤ (IntegralH2 M) + Module.finrank ℤ (IntegralH2 N) := by
  let e := (integralH2Equiv f hf g hg).toAddEquiv.toIntLinearEquiv
    (modM := inferInstance) (modM₂ := Prod.instModule)
  let : Module ℤ (IntegralH2 M × IntegralH2 N) := Prod.instModule
  let := integralH2_finite_of_closed_simplyConnected M
  let := integralH2_finite_of_closed_simplyConnected N
  let := integralH2_free_of_closed_simplyConnected M
  let := integralH2_free_of_closed_simplyConnected N
  rw [e.finrank_eq, Module.finrank_prod]

/-- The integral pairing isometry extends to the actual rationalized lattices.
The two input orientations are still those induced by the collapse maps. -/
theorem exists_intersectionLattice_isometry
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) :
    ∃ (uM : integralSingularHomology 4 M) (uN : integralSingularHomology 4 N)
      (hM : IsFundamentalClass4 uM) (hN : IsFundamentalClass4 uN),
      Nonempty (Isometry (intersectionLattice u hu)
        ((intersectionLattice uM hM).orthogonalSum (intersectionLattice uN hN))) := by
  obtain ⟨uM, uN, hM, hN, ⟨e⟩⟩ := exists_intersectionForm_isometry f hf g hg u hu
  let : Module ℤ (IntegralH2 M × IntegralH2 N) := Prod.instModule
  let F := (((intersectionLatticeIsometry u hu).symm.trans e).trans
    ((intersectionLatticeIsometry uM hM).prodCongr
      (intersectionLatticeIsometry uN hN))).trans
        ((intersectionLattice uM hM).orthogonalSumCarrierIsometry
          (intersectionLattice uN hN)).symm
  exact ⟨uM, uN, hM, hN, ⟨Isometry.ofCarrierEquiv F.toLinearEquiv
    (fun a b => F.map_app b a)⟩⟩

/-- Actual signature adds and actual parity is the conjunction of input parities,
for the orientations induced by the two geometric collapse maps. -/
theorem exists_intersection_invariants
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) :
    ∃ (uM : integralSingularHomology 4 M) (uN : integralSingularHomology 4 N)
      (hM : IsFundamentalClass4 uM) (hN : IsFundamentalClass4 uN),
      intersectionSignature u hu = intersectionSignature uM hM + intersectionSignature uN hN ∧
      ((∀ a, Even (intersectionForm u a a)) ↔
        (∀ a, Even (intersectionForm uM a a)) ∧ ∀ a, Even (intersectionForm uN a a)) := by
  obtain ⟨uM, uN, hM, hN, ⟨e⟩⟩ := exists_intersectionLattice_isometry f hf g hg u hu
  refine ⟨uM, uN, hM, hN, e.signatureNumber_eq.trans (signatureNumber_orthogonalSum _ _), ?_⟩
  rw [← intersectionLattice_isEven_iff u hu, ← intersectionLattice_isEven_iff uM hM,
    ← intersectionLattice_isEven_iff uN hN, e.isEven_iff, isEven_orthogonalSum_iff]

/-- The parity formula holds for independently prescribed input fundamental
classes, since changing the sign of an orientation preserves evenness. -/
theorem intersectionForm_even_iff
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u)
    (uM : integralSingularHomology 4 M) (hM : IsFundamentalClass4 uM)
    (uN : integralSingularHomology 4 N) (hN : IsFundamentalClass4 uN) :
    (∀ a, Even (intersectionForm u a a)) ↔
      (∀ a, Even (intersectionForm uM a a)) ∧ ∀ a, Even (intersectionForm uN a a) := by
  obtain ⟨vM, vN, hvM, hvN, _, h⟩ := exists_intersection_invariants f hf g hg u hu
  rw [h, Smoothability.intersectionForm_even_iff uM vM hM hvM,
    Smoothability.intersectionForm_even_iff uN vN hN hvN]

end Smoothability.ChartConnectedSum

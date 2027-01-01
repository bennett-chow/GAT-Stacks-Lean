/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntersectionInvariants
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum

/-! # Invariants of actual integral intersection forms under an orthogonal sum

The input is an integral isometry on the entire original singular cohomology, as supplied by
the proved oriented connected-sum theorem. Rationalization transports this same isometry.
-/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open TauCeti.IntegralLattice

namespace Smoothability

variable {X M N : Type}
  [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace Model4 N] [SimplyConnectedSpace N]
variable (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
  (uM : integralSingularHomology 4 M) (hM : IsFundamentalClass4 uM)
  (uN : integralSingularHomology 4 N) (hN : IsFundamentalClass4 uN)
  (e : @LinearMap.BilinForm.IsometryEquiv ℤ
    (IntegralH2 X) (IntegralH2 M × IntegralH2 N)
    _ _ _ _ Prod.instModule (intersectionForm u)
    (prod (intersectionForm uM) (intersectionForm uN)))

/-- The actual integral direct-sum isometry extends to the same rationalized lattices. -/
@[expose] def intersectionLatticeOrthogonalSumIsometry :
    Isometry (intersectionLattice u hu)
      ((intersectionLattice uM hM).orthogonalSum (intersectionLattice uN hN)) := by
  let : Module ℤ (IntegralH2 M × IntegralH2 N) := Prod.instModule
  let f := (((intersectionLatticeIsometry u hu).symm.trans e).trans
    ((intersectionLatticeIsometry uM hM).prodCongr (intersectionLatticeIsometry uN hN))).trans
      ((intersectionLattice uM hM).orthogonalSumCarrierIsometry
        (intersectionLattice uN hN)).symm
  exact Isometry.ofCarrierEquiv f.toLinearEquiv (fun a b => f.map_app b a)

include e in
/-- Signature adds for an isometry of the entire actual integral forms. -/
theorem intersectionSignature_orthogonalSum :
    intersectionSignature u hu = intersectionSignature uM hM + intersectionSignature uN hN :=
  (intersectionLatticeOrthogonalSumIsometry u hu uM hM uN hN e).signatureNumber_eq.trans
    (signatureNumber_orthogonalSum _ _)

include hM hN e in
omit [T2Space X] [CompactSpace X] [ChartedSpace Model4 X] [SimplyConnectedSpace X] in
/-- Rank adds on the original integral singular cohomology carriers. -/
theorem integralH2_finrank_orthogonalSum :
    Module.finrank ℤ (IntegralH2 X) =
      Module.finrank ℤ (IntegralH2 M) + Module.finrank ℤ (IntegralH2 N) := by
  let : Module ℤ (IntegralH2 M × IntegralH2 N) := Prod.instModule
  let := integralH2_finite uM hM
  let := integralH2_finite uN hN
  let := integralH2_free uM hM
  let := integralH2_free uN hN
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod]

include e in
omit [T2Space X] [CompactSpace X] [ChartedSpace Model4 X] [SimplyConnectedSpace X]
  [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M]
  [T2Space N] [CompactSpace N] [ChartedSpace Model4 N] [SimplyConnectedSpace N] in
/-- Evenness of the entire direct sum is equivalent to evenness of both entire summands. -/
theorem intersection_even_orthogonalSum_iff :
    (∀ a : IntegralH2 X, Even (intersectionForm u a a)) ↔
      (∀ b : IntegralH2 M, Even (intersectionForm uM b b)) ∧
      (∀ c : IntegralH2 N, Even (intersectionForm uN c c)) := by
  let : Module ℤ (IntegralH2 M × IntegralH2 N) := Prod.instModule
  constructor
  · intro h
    constructor
    · intro b
      have hb := h (e.symm (b, 0))
      rw [← e.map_app, show e (e.symm (b, 0)) = (b, 0) from
        e.toLinearEquiv.apply_symm_apply (b, 0)] at hb
      simpa only [prod_apply, map_zero, LinearMap.zero_apply, add_zero] using hb
    · intro c
      have hc := h (e.symm (0, c))
      rw [← e.map_app, show e (e.symm (0, c)) = (0, c) from
        e.toLinearEquiv.apply_symm_apply (0, c)] at hc
      simpa only [prod_apply, map_zero, LinearMap.zero_apply, zero_add] using hc
  · rintro ⟨hM, hN⟩ a
    rw [← e.map_app, prod_apply]
    exact (hM (e a).1).add (hN (e a).2)

end Smoothability

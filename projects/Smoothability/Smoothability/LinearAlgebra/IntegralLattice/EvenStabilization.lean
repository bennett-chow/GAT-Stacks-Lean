/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.EvenCoreOverlattice
public import Smoothability.LinearAlgebra.IntegralLattice.OddHyperbolicPlane
public import Smoothability.LinearAlgebra.IntegralLattice.OverlatticeTransport

/-!
# Passing from odd stabilization to even hyperbolic stabilization

An isometry `C ⊥ ⟨1,-1⟩ ≃ D ⊥ ⟨1,-1⟩` of even unimodular summands
restricts to their intrinsic even cores. Transport one even unimodular
overlattice of the first core; the four-element classification identifies it
with `D ⊥ H`. This proves `C ⊥ H ≃ D ⊥ H` without cancelling a hyperbolic plane.
-/

public section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Odd stabilization determines even hyperbolic stabilization for even
unimodular lattices. Neither summand needs to be indefinite or nonzero. -/
noncomputable def hyperbolicStabilizationIsometryOfOddStabilization
    (C : IntegralLattice V) (D : IntegralLattice W)
    (hCE : C.IsEven) (hCU : C.IsUnimodular) (hDE : D.IsEven)
    (e : Isometry (C.orthogonalSum oddHyperbolicPlane) (D.orthogonalSum oddHyperbolicPlane)) :
    Isometry (C.orthogonalSum hyperbolicPlane) (D.orthogonalSum hyperbolicPlane) := by
  have hDU : D.IsUnimodular :=
    ((isUnimodular_orthogonalSum_iff D oddHyperbolicPlane).mp
      (e.isUnimodular_iff.mp ((isUnimodular_orthogonalSum_iff C oddHyperbolicPlane).mpr
        ⟨hCU, isUnimodular_oddHyperbolicPlane⟩))).1
  let f : Isometry (C.orthogonalSum doubledHyperbolicPlane)
      (D.orthogonalSum doubledHyperbolicPlane) :=
    (stabilizedEvenSublatticeIsometry C hCE).trans
      (e.evenSublattice.trans (stabilizedEvenSublatticeIsometry D hDE).symm)
  let N₀ := C.orthogonalSum (hyperbolicAxisOverlattice 0)
  let N := N₀.transport f.toLinearEquiv
  have hN₀form : N₀.form = (C.orthogonalSum doubledHyperbolicPlane).form := by
    apply LinearMap.ext₂
    intro x y
    simp only [N₀, orthogonalSum_form, orthogonalSumForm_apply, hyperbolicAxisOverlattice_form]
  have hN₀le : (C.orthogonalSum doubledHyperbolicPlane).carrier ≤ N₀.carrier := by
    rw [orthogonalSum_carrier, show N₀.carrier =
      C.carrier.prod (hyperbolicAxisOverlattice 0).carrier from orthogonalSum_carrier _ _]
    exact Submodule.prod_mono le_rfl (doubledHyperbolic_carrier_le_axis 0)
  have hN₀E : N₀.IsEven :=
    (C.isEven_orthogonalSum_iff _).mpr ⟨hCE, isEven_hyperbolicAxisOverlattice 0⟩
  have hN₀U : N₀.IsUnimodular :=
    (isUnimodular_orthogonalSum_iff C _).mpr ⟨hCU, isUnimodular_hyperbolicAxisOverlattice 0⟩
  have hNform : N.form = (D.orthogonalSum doubledHyperbolicPlane).form :=
    f.transport_overlattice_form N₀ hN₀form
  have hNle : (D.orthogonalSum doubledHyperbolicPlane).carrier ≤ N.carrier :=
    f.carrier_le_transport_overlattice N₀ hN₀le
  have hNE : N.IsEven := (N₀.transportIsometry f.toLinearEquiv).isEven_iff.mp hN₀E
  have hNU : N.IsUnimodular := (N₀.transportIsometry f.toLinearEquiv).isUnimodular_iff.mp hN₀U
  exact (((Isometry.refl C).orthogonalSum (hyperbolicAxisOverlatticeIsometry 0)).trans
    (N₀.transportIsometry f.toLinearEquiv)).trans
      (evenOverlatticeHyperbolicIsometry D N hNform hNle hDU hNE hNU).symm

end TauCeti.IntegralLattice

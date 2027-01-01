/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.EvenStabilization

/-!
# The two even unimodular extensions of the intrinsic even core

This exports the four-element calculation on the intrinsic parity sublattice
itself, using transport through the proved core isometry. The two extensions
are actual sublattices of the original rational space, with a unique index.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The two half-axis extensions, expressed in the original odd-stabilized ambient space. -/
noncomputable def evenCoreAxisOverlattice (C : IntegralLattice V) (hC : C.IsEven)
    (i : Fin 2) : IntegralLattice (V × (Fin 2 → ℚ)) :=
  (C.orthogonalSum (hyperbolicAxisOverlattice i)).transport
    (stabilizedEvenSublatticeIsometry C hC).toLinearEquiv

/-- The two actual extensions of the intrinsic core are distinct. -/
theorem evenCoreAxisOverlattice_injective (C : IntegralLattice V) (hC : C.IsEven) :
    Function.Injective (evenCoreAxisOverlattice C hC) := by
  exact (transport_injective (stabilizedEvenSublatticeIsometry C hC).toLinearEquiv).comp
    (orthogonalSum_hyperbolicAxis_injective C)

/-- Each intrinsic extension is integrally isometric to `C ⊥ H`. -/
noncomputable def evenCoreAxisOverlatticeIsometry (C : IntegralLattice V) (hC : C.IsEven)
    (i : Fin 2) : Isometry (C.orthogonalSum hyperbolicPlane) (evenCoreAxisOverlattice C hC i) :=
  ((Isometry.refl C).orthogonalSum (hyperbolicAxisOverlatticeIsometry i)).trans
    ((C.orthogonalSum (hyperbolicAxisOverlattice i)).transportIsometry
      (stabilizedEvenSublatticeIsometry C hC).toLinearEquiv)

/-- The intrinsic even core has exactly two even unimodular overlattices.
This is an equality classification in its actual rational ambient space. -/
theorem even_core_overlattice_iff_unique_axis (C : IntegralLattice V)
    (hCE : C.IsEven) (hCU : C.IsUnimodular) (N : IntegralLattice (V × (Fin 2 → ℚ))) :
    (N.form = (C.orthogonalSum oddHyperbolicPlane).evenSublattice.form ∧
      (C.orthogonalSum oddHyperbolicPlane).evenSublattice.carrier ≤ N.carrier ∧
      N.IsEven ∧ N.IsUnimodular) ↔
      ∃! i : Fin 2, N = evenCoreAxisOverlattice C hCE i := by
  let f := stabilizedEvenSublatticeIsometry C hCE
  constructor
  · rintro ⟨hform, hle, hE, hU⟩
    let P := N.transport f.toLinearEquiv.symm
    have hPform : P.form = (C.orthogonalSum doubledHyperbolicPlane).form := by
      simpa only [Isometry.symm_toLinearEquiv] using f.symm.transport_overlattice_form N hform
    have hPle : (C.orthogonalSum doubledHyperbolicPlane).carrier ≤ P.carrier := by
      simpa only [Isometry.symm_toLinearEquiv] using f.symm.carrier_le_transport_overlattice N hle
    have hPE : P.IsEven := (N.transportIsometry f.toLinearEquiv.symm).isEven_iff.mp hE
    have hPU : P.IsUnimodular := (N.transportIsometry f.toLinearEquiv.symm).isUnimodular_iff.mp hU
    obtain ⟨i, hi, _⟩ := (even_unimodular_overlattice_iff_unique_axis C hCE hCU P).mp
      ⟨hPform, hPle, hPE, hPU⟩
    have hN : N = evenCoreAxisOverlattice C hCE i := by
      have hh := congrArg (fun L => L.transport f.toLinearEquiv) hi
      simpa only [P, transport_transport_symm,
        evenCoreAxisOverlattice, f] using hh
    exact ⟨i, hN, fun j hj => evenCoreAxisOverlattice_injective C hCE (hj.symm.trans hN)⟩
  · rintro ⟨i, rfl, _⟩
    have haxis := (even_unimodular_overlattice_iff_unique_axis C hCE hCU
      (C.orthogonalSum (hyperbolicAxisOverlattice i))).mpr
        ⟨i, rfl, fun j hj => orthogonalSum_hyperbolicAxis_injective C hj.symm⟩
    refine ⟨f.transport_overlattice_form _ haxis.1,
      f.carrier_le_transport_overlattice _ haxis.2.1, ?_, ?_⟩
    · exact ((C.orthogonalSum (hyperbolicAxisOverlattice i)).transportIsometry
        f.toLinearEquiv).isEven_iff.mp haxis.2.2.1
    · exact ((C.orthogonalSum (hyperbolicAxisOverlattice i)).transportIsometry
        f.toLinearEquiv).isUnimodular_iff.mp haxis.2.2.2

end TauCeti.IntegralLattice

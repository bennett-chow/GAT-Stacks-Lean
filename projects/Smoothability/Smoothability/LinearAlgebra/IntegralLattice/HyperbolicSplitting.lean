/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.PrimitiveIsotropy
public import Smoothability.LinearAlgebra.IntegralLattice.HyperbolicDiscriminant
public import Smoothability.LinearAlgebra.BilinearForm.IntegralSplitting
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum

/-! # Splitting an actual hyperbolic summand from even indefinite unimodular lattices -/

public section

namespace TauCeti.IntegralLattice

open LinearMap.BilinForm

/-- The pair-coordinate hyperbolic form is isometric to the standard hyperbolic
lattice's actual integral carrier pairing. -/
noncomputable def hyperbolicCarrierIsometry :
    Smoothability.EvenCore.hyperbolicPlane.IsometryEquiv hyperbolicPlane.integralForm := by
  let e : (Matrix.toBilin' !![(0 : ℤ), 1; 1, 0]).IsometryEquiv hyperbolicPlane.integralForm :=
    (Pi.basisFun ℤ (Fin 2)).isometryEquivOfToMatrixEq hyperbolicPlaneBasis (by
      ext i j
      have h := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℤ => G i j)
        gramMatrix_hyperbolicPlaneBasis
      simpa only [toMatrix_apply, Pi.basisFun_apply, Matrix.toBilin'_single,
        gramMatrix_apply] using h.symm)
  exact integralHyperbolicMatrixIsometry.trans e

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A hyperbolic pair gives an isometry from its rationalized integral orthogonal
complement plus the standard hyperbolic lattice onto the original lattice. -/
noncomputable def hyperbolicComplementSumIsometry (L : IntegralLattice V) (e f : L)
    (hee : L.integralForm e e = 0) (hff : L.integralForm f f = 0)
    (hef : L.integralForm e f = 1) :
    Isometry
      ((ofIntegralForm
        (L.integralForm.restrict (L.integralForm.orthogonal (Submodule.span ℤ {e, f})))
        (L.isSymm_integralForm.restrict _)).orthogonalSum hyperbolicPlane) L := by
  let T := L.integralForm.orthogonal (Submodule.span ℤ {e, f})
  let C := ofIntegralForm (L.integralForm.restrict T) (L.isSymm_integralForm.restrict T)
  let c := ofIntegralForm.carrierIsometry (L.integralForm.restrict T)
    (L.isSymm_integralForm.restrict T)
  let g := (orthogonalSumCarrierIsometry C hyperbolicPlane).trans
    ((c.symm.prodCongr hyperbolicCarrierIsometry.symm).trans
      ((prodCommIsometry _ _).trans
        (L.isSymm_integralForm.integralHyperbolicSplittingIsometry e f hee hff hef)))
  exact Isometry.ofCarrierEquiv g.toLinearEquiv (fun x y => g.map_app y x)

/-- Every even indefinite unimodular lattice is the orthogonal sum of an even
unimodular lattice and a hyperbolic plane. The complement is the rationalization
of an actual integral submodule, and may be definite or zero. -/
theorem exists_even_unimodular_hyperbolic_splitting (L : IntegralLattice V)
    (hU : L.IsUnimodular) (hI : L.IsIndefinite) (hE : L.IsEven) :
    ∃ S : Submodule ℤ L,
      let C := ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S)
      C.IsEven ∧ C.IsUnimodular ∧ Nonempty (Isometry (C.orthogonalSum hyperbolicPlane) L) := by
  let := L.isPerfPair_integralForm hU
  obtain ⟨e, he, hee⟩ := L.exists_primitive_isotropic_of_indefinite hU hI
  have heven : ∀ x : L, Even (L.integralForm x x) :=
    (L.isEven_iff_of_integralForm_equiv L.integralForm (LinearEquiv.refl ℤ L)
      (fun _ => rfl)).mp hE
  obtain ⟨f, hef, hff⟩ :=
    L.isSymm_integralForm.exists_hyperbolic_partner_of_isPrimitive he hee heven
  let S := L.integralForm.orthogonal (Submodule.span ℤ {e, f})
  let B := L.integralForm.restrict S
  have hB : B.IsSymm := L.isSymm_integralForm.restrict S
  let : B.IsPerfPair := L.integralForm.isPerfPair_orthogonal_of_isCompl L.isSymm_integralForm _
    (L.isSymm_integralForm.isCompl_span_pair_of_isotropic hee hef)
  let C := ofIntegralForm B hB
  have hCE : C.IsEven :=
    (C.isEven_iff_of_integralForm_equiv B (ofIntegralForm.carrierIsometry B hB).toLinearEquiv
      (fun x => (ofIntegralForm.carrierIsometry B hB).map_app x x)).mpr (fun x => heven x)
  exact ⟨S, hCE, isUnimodular_ofIntegralForm B hB,
    ⟨L.hyperbolicComplementSumIsometry e f hee hff hef⟩⟩

end TauCeti.IntegralLattice

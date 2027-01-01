/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.FiniteSums

/-! # Unit-line and hyperbolic-plane splittings over the integers -/

public section

namespace LinearMap.BilinForm

/-- The coordinate line and its one-by-one Gram matrix describe the same integral form. -/
def integralLineMatrixIsometry (a : ℤ) :
    (integralLine a).IsometryEquiv (Matrix.toBilin' (fun _ _ : Fin 1 => a)) where
  toLinearEquiv := (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  map_app' x y := by
    erw [Matrix.toBilin'_apply]
    simp [integralLine_apply]
    ring

/-- Pair coordinates identify the hyperbolic plane with its standard Gram matrix. -/
def integralHyperbolicMatrixIsometry :
    Smoothability.EvenCore.hyperbolicPlane.IsometryEquiv
      (Matrix.toBilin' !![(0 : ℤ), 1; 1, 0]) where
  toLinearEquiv := (LinearEquiv.piFinTwo ℤ (fun _ => ℤ)).symm
  map_app' x y := by
    simp [Matrix.toBilin'_apply, Fin.sum_univ_succ, Smoothability.EvenCore.hyperbolicPlane_apply,
      LinearEquiv.piFinTwo]

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M}

/-- A vector of unit norm splits off its exact rank-one integral form. -/
noncomputable def IsSymm.integralUnitSplittingIsometry (hB : B.IsSymm) (x : M)
    (hx : IsUnit (B x x)) :
    ((integralLine (B x x)).prod (B.restrict (B.orthogonal (ℤ ∙ x)))).IsometryEquiv B := by
  let v : Fin 1 → M := fun _ => x
  let G : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => B x x
  have hG : ∀ i j, B (v i) (v j) = G i j := fun _ _ => rfl
  have hdet : IsUnit G.det := by
    have heq : G.det = B x x := Matrix.det_unique G
    rwa [heq]
  have hr : Set.range v = {x} := Set.range_const
  let f := hB.gramBlockSplittingIsometry v G hG hdet
  rw [hr] at f
  exact ((integralLineMatrixIsometry (B x x)).prodCongr (IsometryEquiv.refl _)).trans f

/-- A hyperbolic pair splits off an actual integral hyperbolic plane. -/
noncomputable def IsSymm.integralHyperbolicSplittingIsometry (hB : B.IsSymm) (e f : M)
    (hee : B e e = 0) (hff : B f f = 0) (hef : B e f = 1) :
    (Smoothability.EvenCore.hyperbolicPlane.prod
      (B.restrict (B.orthogonal (Submodule.span ℤ {e, f})))).IsometryEquiv B := by
  let v : Fin 2 → M := ![e, f]
  let G : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
  have hfe : B f e = 1 := (hB.eq f e).trans hef
  have hG : ∀ i j, B (v i) (v j) = G i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v, G, hee, hff, hef, hfe]
  have hdet : IsUnit G.det := by norm_num [G, Matrix.det_fin_two]
  have hr : Set.range v = {e, f} := by ext z; simp [v, eq_comm, or_comm]
  let h := hB.gramBlockSplittingIsometry v G hG hdet
  rw [hr] at h
  exact (integralHyperbolicMatrixIsometry.prodCongr (IsometryEquiv.refl _)).trans h

/-- The orthogonal complement to a unit vector remains perfect. -/
theorem IsSymm.isPerfPair_unitComplement [B.IsPerfPair] (hB : B.IsSymm) (x : M)
    (hx : IsUnit (B x x)) : (B.restrict (B.orthogonal (ℤ ∙ x))).IsPerfPair :=
  B.isPerfPair_orthogonal_of_isCompl hB _
    (B.isCompl_span_singleton_orthogonal_of_isUnit x hx)

/-- Splitting a unit vector lowers integral rank by exactly one. -/
theorem IsSymm.finrank_unitComplement_add_one [Module.Free ℤ M] [Module.Finite ℤ M]
    (hB : B.IsSymm) (x : M) (hx : IsUnit (B x x)) :
    Module.finrank ℤ (B.orthogonal (ℤ ∙ x)) + 1 = Module.finrank ℤ M := by
  let : Module.Free ℤ (B.orthogonal (ℤ ∙ x)) := Submodule.free_of_isPrincipalIdealRing _
  have h := (hB.integralUnitSplittingIsometry x hx).toLinearEquiv.finrank_eq
  simpa only [Module.finrank_prod, Module.finrank_self, Nat.add_comm] using h

end LinearMap.BilinForm

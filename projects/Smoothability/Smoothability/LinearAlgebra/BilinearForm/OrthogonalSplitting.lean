/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.Isotropic
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.BilinearForm.Modular
public import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Integral orthogonal splittings

A perfect Gram block splits off over the coefficient ring itself. In particular,
a primitive isotropic vector in a perfect integral pairing yields a rank-two
orthogonal summand. The complement retains perfectness, and in the even case
the summand is a hyperbolic plane.
-/

public section

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An internal orthogonal sum is isometric to the product of its restricted
forms. This construction preserves the coefficient ring. -/
noncomputable def orthogonalSumIsometryOfIsCompl (B : LinearMap.BilinForm R M)
    (hB : B.IsRefl) (S T : Submodule R M) (h : IsCompl S T)
    (horth : T ≤ B.orthogonal S) :
    ((B.restrict S).prod (B.restrict T)).IsometryEquiv B where
  __ := S.prodEquivOfIsCompl T h
  map_app' x y := by
    change B (S.prodEquivOfIsCompl T h x) (S.prodEquivOfIsCompl T h y) = _
    rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl']
    have hst : B x.1 y.2 = 0 := horth y.2.2 x.1 x.1.2
    have hts : B x.2 y.1 = 0 := hB.eq_zero (horth x.2.2 y.1 y.1.2)
    simp [hst, hts]

@[simp]
theorem orthogonalSumIsometryOfIsCompl_apply (B : LinearMap.BilinForm R M)
    (hB : B.IsRefl) (S T : Submodule R M) (h : IsCompl S T)
    (horth : T ≤ B.orthogonal S) (x : S × T) :
    B.orthogonalSumIsometryOfIsCompl hB S T h horth x = (x.1 : M) + (x.2 : M) := by
  exact Submodule.coe_prodEquivOfIsCompl' S T h x

/-- The orthogonal complement of a perfect summand in a symmetric perfect
pairing is itself perfect. -/
theorem isPerfPair_orthogonal_of_isCompl (B : LinearMap.BilinForm R M) [B.IsPerfPair]
    (hB : B.IsSymm) (S : Submodule R M) (hS : IsCompl S (B.orthogonal S)) :
    (B.restrict (B.orthogonal S)).IsPerfPair := by
  have hdouble := B.orthogonal_orthogonal_of_isCompl hB.isRefl
    (LinearMap.IsPerfPair.separatingRight (p := B) inferInstance) S hS
  exact B.isPerfPair_restrict_of_isCompl_orthogonal hB _ (by rw [hdouble]; exact hS.symm)

/-- An isotropic vector pairing to one with a second vector has a nonsingular
binary Gram block. No ambient nondegeneracy is required. -/
theorem IsSymm.linearIndependent_pair_of_isotropic {B : LinearMap.BilinForm R M}
    (hB : B.IsSymm) {e f : M} (hee : B e e = 0) (hef : B e f = 1) :
    LinearIndependent R ![e, f] := by
  let G : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, B f f]
  have hfe : B f e = 1 := (hB.eq f e).trans hef
  apply linearIndependent_of_isUnit_det (B := B) (a := (1 : R)) (G := G) (one_mem _)
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [G, hee, hef, hfe]
  · simp [G, Matrix.det_fin_two]

/-- The span of a unit-pairing isotropic pair carries a perfect pairing. -/
theorem IsSymm.isPerfPair_span_pair_of_isotropic {B : LinearMap.BilinForm R M}
    (hB : B.IsSymm) {e f : M} (hee : B e e = 0) (hef : B e f = 1) :
    (B.restrict (Submodule.span R {e, f})).IsPerfPair := by
  let G : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, B f f]
  have hfe : B f e = 1 := (hB.eq f e).trans hef
  have hg : ∀ i j, B (![e, f] i) (![e, f] j) = (1 : R) * G i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [G, hee, hef, hfe]
  have hd : IsUnit G.det := by
    simp [G, Matrix.det_fin_two]
  have hr : Set.range (![e, f] : Fin 2 → M) = {e, f} := by
    ext x
    simp [eq_comm, or_comm]
  rw [← hr]
  exact isModular_one_iff.mp
    (isModular_restrict_span_range (one_mem (nonZeroDivisors R)) hg hd)

/-- A unit-pairing isotropic pair splits off orthogonally over the original
coefficient ring. -/
theorem IsSymm.isCompl_span_pair_of_isotropic {B : LinearMap.BilinForm R M}
    (hB : B.IsSymm) {e f : M} (hee : B e e = 0) (hef : B e f = 1) :
    IsCompl (Submodule.span R {e, f}) (B.orthogonal (Submodule.span R {e, f})) := by
  have := hB.isPerfPair_span_pair_of_isotropic hee hef
  exact B.isCompl_orthogonal_of_restrict_bijective _ (hB.restrict _)
    (LinearMap.IsPerfPair.bijective_left _)

/-- The unit-pairing isotropic plane has rank two. -/
theorem IsSymm.finrank_span_pair_of_isotropic [Nontrivial R]
    {B : LinearMap.BilinForm R M} (hB : B.IsSymm) {e f : M}
    (hee : B e e = 0) (hef : B e f = 1) :
    Module.finrank R (Submodule.span R {e, f}) = 2 := by
  have hr : Set.range (![e, f] : Fin 2 → M) = {e, f} := by
    ext x
    simp [eq_comm, or_comm]
  rw [← hr]
  exact finrank_span_eq_card (hB.linearIndependent_pair_of_isotropic hee hef)

end LinearMap.BilinForm

namespace LinearMap.BilinForm.IsSymm

variable {M : Type*} [AddCommGroup M]

/-- In an even perfect integral form, a primitive isotropic vector has an
isotropic partner pairing to one. The original primitive vector is retained. -/
theorem exists_hyperbolic_partner_of_isPrimitive {B : LinearMap.BilinForm ℤ M}
    [B.IsPerfPair] (hB : B.IsSymm) {e : M} (he : TauCeti.IsPrimitive e)
    (hee : B e e = 0) (heven : ∀ x : M, Even (B x x)) :
    ∃ f : M, B e f = 1 ∧ B f f = 0 := by
  obtain ⟨f, hef⟩ := hB.exists_pairing_eq_one_of_isPrimitive he
  obtain ⟨d, hd⟩ := heven f
  have hfe : B f e = 1 := (hB.eq f e).trans hef
  refine ⟨f - d • e, ?_, ?_⟩
  · simp [hee, hef]
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hee, hef, hfe, hd]
    ring

end LinearMap.BilinForm.IsSymm

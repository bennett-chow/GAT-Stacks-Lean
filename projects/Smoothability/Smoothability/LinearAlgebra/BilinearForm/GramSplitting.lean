/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.OrthogonalSplitting
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Explicit integral Gram-block splittings

A finite Gram block of unit determinant has its exact matrix form as an
orthogonal direct summand. The construction works over any commutative ring;
in particular, its inverse is integral when the coefficient ring is `ℤ`.
-/

public section

namespace LinearMap.BilinForm

variable {R M N M' N' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- The product of two isometries of bilinear forms. -/
def IsometryEquiv.prodCongr {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N}
    {B' : LinearMap.BilinForm R M'} {C' : LinearMap.BilinForm R N'}
    (f : B.IsometryEquiv B') (g : C.IsometryEquiv C') :
    (B.prod C).IsometryEquiv (B'.prod C') where
  __ := f.toLinearEquiv.prodCongr g.toLinearEquiv
  map_app' x y := by
    change B'.prod C' (f x.1, g x.2) (f y.1, g y.2) = _
    simp only [prod_apply, f.map_app, g.map_app]

@[simp]
theorem IsometryEquiv.prodCongr_apply {B : LinearMap.BilinForm R M}
    {C : LinearMap.BilinForm R N} {B' : LinearMap.BilinForm R M'}
    {C' : LinearMap.BilinForm R N'} (f : B.IsometryEquiv B') (g : C.IsometryEquiv C')
    (x : M × N) : f.prodCongr g x = (f x.1, g x.2) := by
  rfl

@[simp]
theorem IsometryEquiv.trans_apply {B : LinearMap.BilinForm R M}
    {C : LinearMap.BilinForm R N} {D : LinearMap.BilinForm R M'}
    (f : B.IsometryEquiv C) (g : C.IsometryEquiv D) (x : M) :
    f.trans g x = g (f x) := by
  rfl

@[simp]
theorem IsometryEquiv.refl_apply (B : LinearMap.BilinForm R M) (x : M) :
    IsometryEquiv.refl B x = x := by
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Gram block of unit determinant splits off as its exact matrix form,
with the actual integral orthogonal complement as the second factor. -/
noncomputable def IsSymm.gramBlockSplittingIsometry {B : LinearMap.BilinForm R M}
    (hB : B.IsSymm) (v : ι → M) (G : Matrix ι ι R)
    (hG : ∀ i j, B (v i) (v j) = G i j) (hdet : IsUnit G.det) :
    (G.toBilin'.prod
      (B.restrict (B.orthogonal (Submodule.span R (Set.range v))))).IsometryEquiv B := by
  have hg : ∀ i j, B (v i) (v j) = (1 : R) * G i j := by simpa using hG
  let b := Module.Basis.span
    (linearIndependent_of_isUnit_det (one_mem (nonZeroDivisors R)) hg hdet)
  have hmat : (B.restrict (Submodule.span R (Set.range v))).toMatrix b = G := by
    ext i j
    simp [b, Module.Basis.span_apply, hG]
  let e : G.toBilin'.IsometryEquiv (B.restrict (Submodule.span R (Set.range v))) :=
    (Pi.basisFun R ι).isometryEquivOfToMatrixEq b (by
      rw [hmat]
      ext i j
      simp [toMatrix_apply])
  have hp : (B.restrict (Submodule.span R (Set.range v))).IsPerfPair :=
    isModular_one_iff.mp (isModular_restrict_span_range (one_mem _) hg hdet)
  have hc := B.isCompl_orthogonal_of_restrict_bijective
    (Submodule.span R (Set.range v)) (hB.restrict _) hp.bijective_left
  exact (e.prodCongr (IsometryEquiv.refl _)).trans
    (B.orthogonalSumIsometryOfIsCompl hB.isRefl _ _ hc le_rfl)


/-- The matrix coordinate basis maps to the prescribed Gram-block vectors. -/
@[simp]
theorem IsSymm.gramBlockSplittingIsometry_apply_basis {B : LinearMap.BilinForm R M}
    (hB : B.IsSymm) (v : ι → M) (G : Matrix ι ι R)
    (hG : ∀ i j, B (v i) (v j) = G i j) (hdet : IsUnit G.det) (i : ι) :
    hB.gramBlockSplittingIsometry v G hG hdet (Pi.single i 1, 0) = v i := by
  rw [← Pi.basisFun_apply R ι i]
  simp only [gramBlockSplittingIsometry, IsometryEquiv.trans_apply,
    IsometryEquiv.prodCongr_apply, IsometryEquiv.refl_apply,
    orthogonalSumIsometryOfIsCompl_apply,
    Module.Basis.isometryEquivOfToMatrixEq_apply_basis, Module.Basis.span_apply,
    Submodule.coe_zero, add_zero]

/-- The complement coordinate maps to the same ambient vector. -/
@[simp]
theorem IsSymm.gramBlockSplittingIsometry_apply_orthogonal {B : LinearMap.BilinForm R M}
    (hB : B.IsSymm) (v : ι → M) (G : Matrix ι ι R)
    (hG : ∀ i j, B (v i) (v j) = G i j) (hdet : IsUnit G.det)
    (t : B.orthogonal (Submodule.span R (Set.range v))) :
    hB.gramBlockSplittingIsometry v G hG hdet (0, t) = (t : M) := by
  simp [gramBlockSplittingIsometry]

end LinearMap.BilinForm

namespace LinearMap.BilinForm.IsSymm

variable {M : Type*} [AddCommGroup M]

/-- Removing a unit-pairing isotropic plane reduces the integral rank by two. -/
theorem finrank_orthogonal_span_pair_add_two [Module.Free ℤ M] [Module.Finite ℤ M]
    {B : LinearMap.BilinForm ℤ M} (hB : B.IsSymm) {e f : M}
    (hee : B e e = 0) (hef : B e f = 1) :
    Module.finrank ℤ (B.orthogonal (Submodule.span ℤ {e, f})) + 2 =
      Module.finrank ℤ M := by
  let S := Submodule.span ℤ ({e, f} : Set M)
  let T := B.orthogonal S
  have : Module.Free ℤ S := Submodule.free_of_isPrincipalIdealRing S
  have : Module.Free ℤ T := Submodule.free_of_isPrincipalIdealRing T
  have hc := hB.isCompl_span_pair_of_isotropic hee hef
  have hrank := (S.prodEquivOfIsCompl T hc).finrank_eq
  rw [Module.finrank_prod, hB.finrank_span_pair_of_isotropic hee hef] at hrank
  simpa only [S, T, Nat.add_comm] using hrank

end LinearMap.BilinForm.IsSymm

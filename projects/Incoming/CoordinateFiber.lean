/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import PowerSeparation
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # The closed fiber of the closure of a rational projective point

The generic coordinates aᵢ generate A. Each homogeneous polynomial of
degree n evaluates to an element of A^n. We work in the polynomial
presentation of the projective spectrum, so a point on the closed fiber
is an actual relevant homogeneous prime containing the defining equations.
-/

noncomputable section

open Set MvPolynomial ProjectiveSpectrum

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R ι : Type*} [CommRing R]

/-- The homogeneous ideal of relations of the tuple a. -/
def genericRelations (a : ι → R) : HomogeneousIdeal (homogeneousSubmodule ι R) :=
  (RingHom.ker (eval a)).homogeneousCore _

/-- Add the ideal defining the closed point of the base. -/
def fiberEquations (a : ι → R) (I : Ideal R) : Ideal (MvPolynomial ι R) :=
  (genericRelations a).toIdeal ⊔ I.map C

/-- The closed subset of the projective spectrum defined by the equations. -/
def coordinateFiber (a : ι → R) (I : Ideal R) :
    Set (ProjectiveSpectrum (homogeneousSubmodule ι R)) :=
  ProjectiveSpectrum.zeroLocus _ (fiberEquations a I : Set (MvPolynomial ι R))

/-- The image in A^n of the degree n part of the polynomial ideal J. -/
def formImage (a : ι → R) (J : Ideal (MvPolynomial ι R)) (n : ℕ) : Ideal R :=
  ((J.restrictScalars R) ⊓ homogeneousSubmodule ι R n).map (aeval a).toLinearMap

theorem mem_formImage (a : ι → R) (J : Ideal (MvPolynomial ι R)) (n : ℕ) (x : R) :
    x ∈ formImage a J n ↔
      ∃ f : MvPolynomial ι R, (f ∈ J ∧ f.IsHomogeneous n) ∧ eval a f = x := Iff.rfl

theorem formImage_mono (a : ι → R) {J L : Ideal (MvPolynomial ι R)} (h : J ≤ L) (n : ℕ) :
    formImage a J n ≤ formImage a L n := by
  rintro _ ⟨f, ⟨hf, hd⟩, rfl⟩
  exact ⟨f, ⟨h hf, hd⟩, rfl⟩

theorem formImage_le_pow (a : ι → R) (J : Ideal (MvPolynomial ι R)) (n : ℕ) :
    formImage a J n ≤ Ideal.span (range a) ^ n := by
  intro x hx
  obtain ⟨f, ⟨_, hd⟩, eq⟩ := (mem_formImage _ _ _ _).mp hx
  exact (Ideal.mem_span_pow_iff_exists_isHomogeneous a x).mpr ⟨f, hd, eq⟩

/-- Two homogeneous representatives of the same degree with the same
evaluation differ by a generic equation. -/
theorem formImage_test (a : ι → R) {J : Ideal (MvPolynomial ι R)}
    (hJ : (genericRelations a).toIdeal ≤ J) {f : MvPolynomial ι R} {n : ℕ}
    (hf : f.IsHomogeneous n) : eval a f ∈ formImage a J n ↔ f ∈ J := by
  rw [mem_formImage]
  refine ⟨?_, fun h => ⟨f, ⟨h, hf⟩, rfl⟩⟩
  rintro ⟨g, ⟨hg, hd⟩, eq⟩
  have hfg : f - g ∈ (genericRelations a).toIdeal := by
    apply Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨n, (homogeneousSubmodule ι R n).sub_mem hf hd⟩
    rw [RingHom.mem_ker, map_sub, eq, sub_self]
  simpa only [sub_add_cancel] using J.add_mem (hJ hfg) hg

variable {a : ι → R} {I : Ideal R}
    (P : ProjectiveSpectrum (homogeneousSubmodule ι R)) (hP : P ∈ coordinateFiber a I)

/-- The exact prime represented by the point contains both kinds of equations. -/
theorem coordinate_equations :
    P ∈ coordinateFiber a I ↔
      (genericRelations a).toIdeal ≤ P.asHomogeneousIdeal.toIdeal ∧
      I.map C ≤ P.asHomogeneousIdeal.toIdeal := by
  change fiberEquations a I ≤ P.asHomogeneousIdeal.toIdeal ↔ _
  exact sup_le_iff

/-- The degreewise prime used by the scalar argument, from a point of
the projective spectrum. -/
def coordinatePrime (hI : I.IsMaximal) (h : P ∈ coordinateFiber a I) :
    FiberPrime I (Ideal.span (range a)) where
  vanish := formImage a P.asHomogeneousIdeal.toIdeal
  base := by
    let J := P.asHomogeneousIdeal.toIdeal
    have hbase : I = J.comap C :=
      hI.eq_of_le (P.isPrime.comap C).ne_top
        (Ideal.map_le_iff_le_comap.mp ((coordinate_equations P).mp h).2)
    ext x
    change x ∈ formImage a J 0 ↔ x ∈ I
    have e := formImage_test a ((coordinate_equations P).mp h).1 (isHomogeneous_C ι x)
    rw [eval_C] at e
    rw [hbase]
    exact e
  prime := by
    intro n m x y hx hy
    obtain ⟨f, hf, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous a x).mp hx
    obtain ⟨g, hg, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous a y).mp hy
    have hJ := ((coordinate_equations P).mp h).1
    rw [← map_mul, formImage_test a hJ (hf.mul hg), formImage_test a hJ hf,
      formImage_test a hJ hg]
    exact P.isPrime.mul_mem_iff_mem_or_mem

end MMPCheck

end

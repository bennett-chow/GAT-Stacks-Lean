/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted audit of linear forms in the Chow–Lu incoming proof.
-/
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # From affine ratios to tests on projective representatives -/

open MvPolynomial

namespace MMPCheck.Projective

variable {ι K : Type*} [Field K]

/-- The relations for the coordinate functions imply the relation for every
linear homogeneous polynomial. We allow a common rescaling of the vector. -/
private lemma linear_relation (I : Ideal (MvPolynomial ι K)) (b : ι)
    (w : ι → K) (c : K) (h : ∀ i, C c * X i - C (w i) * X b ∈ I)
    (g : MvPolynomial ι K) (hg : g.IsHomogeneous 1) :
    C c * g - C (eval w g) * X b ∈ I := by
  have hs : g ∈ Submodule.span K (Set.range (X : ι → MvPolynomial ι K)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hg
  clear hg
  induction hs using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    rw [eval_X]
    exact h i
  | zero => simp
  | add g f _ _ hg hf =>
    rw [map_add, map_add, mul_add, add_mul, add_sub_add_comm]
    exact I.add_mem hg hf
  | smul a g _ hg =>
    rw [smul_eq_C_mul, map_mul, eval_C, map_mul, mul_left_comm (C c) (C a), mul_assoc,
      ← mul_sub]
    exact I.mul_mem_left _ hg

/-- Membership in the actual ideal can be tested on any scaled ratio
vector. The nonvanishing of the denominator is essential here. -/
theorem linear_test (I : Ideal (MvPolynomial ι K)) (b : ι) (hb : X b ∉ I)
    (w : ι → K) (c : K) (hc : c ≠ 0)
    (h : ∀ i, C c * X i - C (w i) * X b ∈ I)
    (g : MvPolynomial ι K) (hg : g.IsHomogeneous 1) :
    g ∈ I ↔ eval w g = 0 := by
  have hrel := linear_relation I b w c h g hg
  have unit (a : K) (ha : a ≠ 0) : IsUnit (C a : MvPolynomial ι K) :=
    (isUnit_iff_ne_zero.mpr ha).map C
  constructor
  · intro hmem
    have hmul := (I.sub_mem_iff_right (I.mul_mem_left (C c) hmem)).mp hrel
    by_contra he
    exact hb ((I.unit_mul_mem_iff_mem (unit _ he)).mp hmul)
  · intro hz
    rw [hz, map_zero, zero_mul, sub_zero] at hrel
    exact (I.unit_mul_mem_iff_mem (unit _ hc)).mp hrel

/-- The quotient representative may differ from the chosen affine lift.
This is the test used in nativeDiscPointLines. -/
theorem representative_test (I : Ideal (MvPolynomial ι K)) (b : ι) (hb : X b ∉ I)
    (w : ι → K) (hw : w ≠ 0) (h : ∀ i, X i - C (w i) * X b ∈ I)
    (g : MvPolynomial ι K) (hg : g.IsHomogeneous 1) :
    g ∈ I ↔ eval (Projectivization.mk K w hw).rep g = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K w hw
  apply linear_test I b hb _ (a : K) a.ne_zero _ g hg
  intro i
  rw [← ha, Units.smul_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← mul_sub]
  exact I.mul_mem_left _ (h i)

/-- A choice of a different denominator at this same point gives the
same projective line. -/
theorem ratios_agree (I : Ideal (MvPolynomial ι K)) (b d : ι) (hb : X b ∉ I)
    (w v : ι → K) (hw : w ≠ 0) (hv : v ≠ 0)
    (h : ∀ i, X i - C (w i) * X b ∈ I)
    (h' : ∀ i, X i - C (v i) * X d ∈ I) :
    Projectivization.mk K w hw = Projectivization.mk K v hv := by
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨w d, ?_⟩
  funext i
  have ht := (linear_test I b hb w 1 one_ne_zero
    (fun j => by rw [map_one, one_mul]; exact h j)
    (X i - C (v i) * X d)
    ((isHomogeneous_X K i).sub ((isHomogeneous_X K d).C_mul (v i)))).mp (h' i)
  rw [map_sub, map_mul, eval_X, eval_C, eval_X, sub_eq_zero] at ht
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  exact ht.symm

end MMPCheck.Projective

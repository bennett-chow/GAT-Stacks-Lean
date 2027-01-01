/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu scalar frame.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Module

/-! # The canonical lattice at a prime divisor

Take a basis in the image of local differentials in the rational vector
space. Over a discrete valuation ring this image is finite and torsion-free.
The determinant in a given rational frame is a generator, including for
the frame transported along the birational field isomorphism.
-/

open Module KaehlerDifferential
open scoped nonZeroDivisors

namespace MMPCheck

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*}

private theorem localized_range {A M N : Type*} [CommRing A] [AddCommGroup M]
    [AddCommGroup N] [Module A M] [Module A N] (S : Submonoid A) (f : M →ₗ[A] N)
    [IsLocalizedModule S f] : IsLocalizedModule S (LinearMap.range f).subtype where
  map_units := IsLocalizedModule.map_units f
  surj y := by
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj S f y
    exact ⟨(f.rangeRestrict x, s), hs⟩
  exists_of_eq h := by
    refine ⟨1, ?_⟩
    rw [one_smul, one_smul]
    exact Subtype.ext h

/-- A finite tuple of local functions gives a basis of the differential
lattice. Its index set can be chosen to be that of the rational frame. -/
theorem local_differential_basis (A : Type*) [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra k A] [Algebra A K] [IsFractionRing A K] [IsScalarTower k A K]
    [Algebra.EssFiniteType k A] [IsPrincipalIdealRing A]
    (Q : Basis ι K (KaehlerDifferential k K)) :
    let F := KaehlerDifferential.map k k A K
    ∃ (a : ι → A) (b : Basis ι A (LinearMap.range F)),
      ∀ i, b i = F.rangeRestrict (D k A (a i)) := by
  intro F
  have : Module.IsTorsionFree A (KaehlerDifferential k K) :=
    .trans_faithfulSMul A K _
  have := Module.finitePresentation_of_finite A (LinearMap.range F)
  let v := F.rangeRestrict ∘ D k A
  have hv : Submodule.span A (Set.range v) = ⊤ := by
    rw [show v = F.rangeRestrict ∘ D k A from rfl, Set.range_comp, ← Submodule.map_span,
      KaehlerDifferential.span_range_derivation, Submodule.map_top, LinearMap.range_rangeRestrict]
  obtain ⟨κ, s, b, hb⟩ := Module.exists_basis_of_span_of_flat v hv
  have := localized_range A⁰ F
  let e := (b.ofIsLocalizedModule K A⁰ (LinearMap.range F).subtype).indexEquiv Q
  refine ⟨s ∘ e.symm, b.reindex e, fun i => ?_⟩
  rw [Basis.reindex_apply, hb]
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- The determinant of the chosen tuple generates every local minor.
The ring isomorphism permits both fields in the discrepancy formula. -/
theorem differential_lattice (A : Type*) [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra k A] [Algebra A K] [IsFractionRing A K] [IsScalarTower k A K]
    [Algebra.EssFiniteType k A] [IsPrincipalIdealRing A]
    (Q : Basis ι K (KaehlerDifferential k K)) {L : Type*} [Field L] [Algebra A L]
    (e : K ≃+* L) (commute : ∀ a : A, e (algebraMap A K a) = algebraMap A L a) :
    let δ := fun u : ι → A =>
      e (Q.det fun i => D k K (e.symm (algebraMap A L (u i))))
    ∃ a : ι → A, δ a ≠ 0 ∧
      Submodule.span A (Set.range δ) = Submodule.span A {δ a} := by
  intro δ
  obtain ⟨a, b, hb⟩ := local_differential_basis A Q
  let G := KaehlerDifferential.map k k A K
  let F := (LinearMap.range G).subtype
  let d := fun x => G.rangeRestrict (D k A x)
  have := localized_range A⁰ G
  let B := b.ofIsLocalizedModule K A⁰ F
  have val (u : ι → A) : δ u = e (Q.det fun i => F (d (u i))) := by
    change δ u = e (Q.det fun i => G (D k A (u i)))
    simp only [δ, G, KaehlerDifferential.map_D, ← commute, RingEquiv.symm_apply_apply]
  have base : δ a = e (Q.det B) := by
    rw [val]
    have h : (fun i => F (d (a i))) = ⇑B := by
      funext i
      change F (G.rangeRestrict (D k A (a i))) = _
      rw [← hb]
      exact (b.ofIsLocalizedModule_apply K A⁰ F i).symm
    rw [h]
  refine ⟨a, base ▸ ?_, le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨a, rfl⟩))⟩
  · exact (map_ne_zero_iff e e.injective).mpr (Q.isUnit_det B).ne_zero
  rintro _ ⟨u, rfl⟩
  let v := fun i => d (u i)
  have mat : B.toMatrix (fun i => F (v i)) = (b.toMatrix v).map (algebraMap A K) := by
    ext i j
    exact b.ofIsLocalizedModule_repr_apply K A⁰ F (v j) i
  apply Submodule.mem_span_singleton.mpr
  refine ⟨b.det v, ?_⟩
  rw [base, val, Algebra.smul_def, ← commute, ← map_mul, mul_comm]
  apply congrArg e
  change Q.det B * algebraMap A K (b.det v) = Q.det (fun i => F (v i))
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Q.toMatrix_mul_toMatrix B (fun i => F (v i)),
    Matrix.det_mul, mat]
  exact congrArg ((Q.toMatrix B).det * ·) ((algebraMap A K).map_det (b.toMatrix v))

end MMPCheck

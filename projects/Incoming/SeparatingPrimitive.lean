/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.FractionRing

/-! # One primitive coordinate separating finitely many marked points -/

open IntermediateField

namespace MMPCheck

variable {k A : Type*} [Field k] [Infinite k] [CommRing A] [Algebra k A]

omit [Infinite k] in
private theorem different_kernel {L : Type*} [Field L] [Algebra k L]
    {f g : A →ₐ[k] L} (h : f ≠ g) :
    LinearMap.ker (f.toLinearMap - g.toLinearMap) ≠ ⊤ := by
  intro he
  apply h
  apply AlgHom.ext
  intro x
  have hx : x ∈ LinearMap.ker (f.toLinearMap - g.toLinearMap) := by rw [he]; trivial
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hx)

/-- Two finite lists may have different value fields. In the application they
are field embeddings restricted to A and evaluations at marked complex points. -/
theorem simultaneous_separation {ι κ L : Type*} [Finite ι] [Finite κ]
    [Field L] [Algebra k L] (f : ι → A →ₐ[k] L) (g : κ → A →ₐ[k] k)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ b : A, Function.Injective (fun i => f i b) ∧ Function.Injective (fun j => g j b) := by
  let I := {a : ι × ι // a.1 ≠ a.2}
  let J := {a : κ × κ // a.1 ≠ a.2}
  let U : I → Submodule k A := fun a =>
    LinearMap.ker ((f a.val.1).toLinearMap - (f a.val.2).toLinearMap)
  let V : J → Submodule k A := fun a =>
    LinearMap.ker ((g a.val.1).toLinearMap - (g a.val.2).toLinearMap)
  have h : ∀ i, Sum.elim U V i ≠ ⊤ := by
    rintro (i | j)
    · exact different_kernel (hf.ne i.property)
    · exact different_kernel (hg.ne j.property)
  obtain ⟨b, hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (Sum.elim U V) h
  refine ⟨b, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    exact hb (.inl ⟨(i, j), hne⟩) (show f i b - f j b = 0 from sub_eq_zero.mpr hij)
  · intro i j hij
    by_contra hne
    exact hb (.inr ⟨(i, j), hne⟩) (show g i b - g j b = 0 from sub_eq_zero.mpr hij)

/-- Choose b in the affine coordinate ring itself. It is then integral over
the polynomial base whenever A is finite over that base. The extra finite
family can consist of all points of the two chosen normalization fibers. -/
theorem separating_primitive (K F L : Type*) [Field K] [Field F] [Field L]
    [Algebra A F] [IsFractionRing A F] [IsDomain A]
    [Algebra k F] [IsScalarTower k A F]
    [Algebra k K] [Algebra K F] [IsScalarTower k K F]
    [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] [IsAlgClosed L]
    {ι : Type*} [Finite ι] (v : ι → A →ₐ[k] k) (hv : Function.Injective v) :
    ∃ b : A, K⟮algebraMap A F b⟯ = ⊤ ∧ Function.Injective (fun i => v i b) := by
  let u : (F →ₐ[K] L) → A →ₐ[k] L := fun σ =>
    (σ.restrictScalars k).comp (IsScalarTower.toAlgHom k A F)
  have hu : Function.Injective u := by
    intro σ τ e
    apply AlgHom.toRingHom_injective
    apply IsFractionRing.ringHom_ext (A := A)
    intro a
    exact AlgHom.congr_fun e a
  obtain ⟨b, hsep, hmarks⟩ := simultaneous_separation u v hu hv
  refine ⟨b, ?_, hmarks⟩
  exact (Field.primitive_element_iff_algHom_eq_of_eval' K L
    (fun _ => IsAlgClosed.splits _) (algebraMap A F b)).mpr hsep

end MMPCheck

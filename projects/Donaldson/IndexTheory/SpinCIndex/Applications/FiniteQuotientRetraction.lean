import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Extension after multiplication by a nonzero scalar

If `A / P` is finitely generated over a principal ideal domain, a nonzero
multiple of the identity of `P` extends to a linear map from `A` into `P`.
Consequently a nonzero multiple of every linear map from `P` extends to `A`.
Neither `A` nor `P` is assumed free or finitely generated.

The proof splits the free quotient of `A / P` by its torsion submodule and
uses a common nonzero annihilator for the finite-generation torsion part.
The auxiliary splitting proves existence of a bound; it does not define or
replace the natural cohomology coefficient map. Over the integers this is
the algebra needed to control the torsion kernel of integral evaluation.
-/

noncomputable section
namespace IndexTheory.SpinCIndex.FiniteQuotientRetraction

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

variable {A : Type*} [AddCommGroup A] [Module R A]

/-- A nonzero multiple of the inclusion has a linear retraction into the same submodule. -/
theorem exists_scaled_retraction (P : Submodule R A) [Module.Finite R (A ⧸ P)] :
    ∃ n : R, n ≠ 0 ∧ ∃ r : A →ₗ[R] P, ∀ p : P, r p.val = n • p := by
  let H := A ⧸ P
  let T := Submodule.torsion R H
  let q : A →ₗ[R] H ⧸ T := T.mkQ.comp P.mkQ
  have hq : Function.Surjective q := T.mkQ_surjective.comp P.mkQ_surjective
  let : Module.Free R (H ⧸ T) := inferInstance
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let r₀ : A →ₗ[R] A := LinearMap.id - s.comp q
  have hr₀ (a : A) : q (r₀ a) = 0 := by
    have h := LinearMap.congr_fun hs (q a)
    change q (s (q a)) = q a at h
    simp [r₀, map_sub, h]
  let : Module.Finite R T := inferInstance
  obtain ⟨n, hnT, hn⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (R := R) (M := T)
    (Submodule.torsion_isTorsion (R := R) (M := H))
  have hn0 : n ≠ 0 := (mem_nonZeroDivisors_iff_ne_zero).mp hn
  have hmem (a : A) : n • r₀ a ∈ P := by
    have ht : P.mkQ (r₀ a) ∈ T := by
      have h := hr₀ a
      exact (Submodule.Quotient.mk_eq_zero T).mp h
    have hzero := (Submodule.mem_annihilator.mp hnT)
      (⟨P.mkQ (r₀ a), ht⟩ : T) (by trivial)
    have h := congrArg Subtype.val hzero
    change n • P.mkQ (r₀ a) = 0 at h
    rw [← map_smul] at h
    exact (Submodule.Quotient.mk_eq_zero P).mp h
  let r : A →ₗ[R] P := (n • r₀).codRestrict P hmem
  refine ⟨n, hn0, r, ?_⟩
  intro p
  apply Subtype.ext
  have hqp : q p.val = 0 := by
    change T.mkQ (P.mkQ p.val) = 0
    have hp : P.mkQ p.val = 0 := (Submodule.Quotient.mk_eq_zero P).mpr p.property
    rw [hp, map_zero]
  change n • (p.val - s (q p.val)) = n • p.val
  rw [hqp, map_zero, sub_zero]

/-- A map from the submodule extends after multiplication by a nonzero scalar. -/
theorem exists_scaled_extension {B : Type*} [AddCommGroup B] [Module R B]
    (P : Submodule R A) [Module.Finite R (A ⧸ P)] (φ : P →ₗ[R] B) :
    ∃ n : R, n ≠ 0 ∧ ∃ ψ : A →ₗ[R] B, ψ.comp P.subtype = n • φ := by
  obtain ⟨n, hn, r, hr⟩ := exists_scaled_retraction P
  refine ⟨n, hn, φ.comp r, ?_⟩
  ext p
  change φ (r p.val) = n • φ p
  rw [hr, map_smul]

end IndexTheory.SpinCIndex.FiniteQuotientRetraction

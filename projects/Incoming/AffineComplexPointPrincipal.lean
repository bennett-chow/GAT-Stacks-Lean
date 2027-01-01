/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import AffineComplexPointCoordinates
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Actual principal domains and fraction evaluation

These constructions use actual scheme points. No analytic topology or manifold is installed.
-/

noncomputable section
open CategoryTheory MvPolynomial

namespace AlgebraicGeometry.AffineComplexCoordinates

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- The principal domain refers to the actual underlying point of the actual Spec morphism. -/
def principalDomain (f : A) : Set (Point A) :=
  {a | a.1 (IsLocalRing.closedPoint ℂ) ∈ PrimeSpectrum.basicOpen f}

/-- Actual scheme principal-open membership is exactly nonvanishing of evaluation. -/
theorem mem_principalDomain_iff (f : A) (a : Point A) :
    a ∈ principalDomain f ↔ pointAlgEquiv A a f ≠ 0 := by
  obtain ⟨ε, rfl⟩ := (pointAlgEquiv A).symm.surjective a
  simp only [Equiv.apply_symm_apply]
  change f ∉ Ideal.comap ε.toRingHom (IsLocalRing.maximalIdeal ℂ) ↔ ε f ≠ 0
  simp [IsLocalRing.maximalIdeal_eq_bot]

/-- When the canonical closed-point equivalence is available, it is the same evaluation. -/
theorem canonical_closedPoint_principal [LocallyOfFiniteType (Spec.algebraMap ℂ A)]
    (f : A) (a : Point A) :
    ((pointEquivClosedPoint (Spec.algebraMap ℂ A)) a).1 ∈ PrimeSpectrum.basicOpen f ↔
      pointAlgEquiv A a f ≠ 0 :=
  mem_principalDomain_iff f a

/-- The same principal domain in the produced finite-presentation coordinates. -/
theorem principalDomain_coordinate_identity {n r : ℕ}
    (π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (F : Fin r → MvPolynomial (Fin n) ℂ)
    (hker : Ideal.span (Set.range F) = RingHom.ker π)
    (hπ : Function.Surjective π) (q : MvPolynomial (Fin n) ℂ) :
    principalDomain (π q) =
      {a | aeval (pointEquivZeroLocus π F hker hπ a).1 q ≠ 0} := by
  ext a
  rw [mem_principalDomain_iff]
  change pointAlgEquiv A a (π q) ≠ 0 ↔
    aeval (fun i => pointAlgEquiv A a (π (X i))) q ≠ 0
  rw [← comp_pi_eq_aeval π (pointAlgEquiv A a)]
  rfl

section Localization

variable {T : Type} [CommRing T] [Algebra A T] [Algebra ℂ T]
  [IsScalarTower ℂ A T] (f : A) [IsLocalization.Away f T]

/-- The actual algebra map of the localization, with the same complex scalar action. -/
abbrev localizationMap : A →ₐ[ℂ] T := Algebra.algHom ℂ A T

/-- Produce the evaluation extension only when the actual denominator evaluates nonzero. -/
def extendHom (ε : A →ₐ[ℂ] ℂ) (hf : ε f ≠ 0) : T →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom f (show IsUnit (ε f) from isUnit_iff_ne_zero.mpr hf)

/-- The extension retains the value of every actual source element. -/
theorem extendHom_base (ε : A →ₐ[ℂ] ℂ) (hf : ε f ≠ 0) (a : A) :
    extendHom (T := T) f ε hf (algebraMap A T a) = ε a := by
  change IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr hf) (algebraMap A T a) = ε a
  exact IsLocalization.Away.lift_eq f (isUnit_iff_ne_zero.mpr hf) a

/-- Uniqueness is the existing localization extensionality theorem. -/
theorem extendHom_unique (ε : A →ₐ[ℂ] ℂ) (hf : ε f ≠ 0)
    (η : T →ₐ[ℂ] ℂ) (hη : η.comp (localizationMap (T := T)) = ε) :
    η = extendHom (T := T) f ε hf := by
  apply IsLocalization.algHom_ext (Submonoid.powers f)
  calc
    η.comp (Algebra.algHom ℂ A T) = ε := hη
    _ = (extendHom (T := T) f ε hf).comp (Algebra.algHom ℂ A T) := by
      apply AlgHom.ext
      intro a
      change ε a = extendHom (T := T) f ε hf (algebraMap A T a)
      exact (extendHom_base (T := T) f ε hf a).symm

/-- Produce an actual complex point of the localization from a point in the principal domain. -/
def extendedPoint (a : Point A) (hf : pointAlgEquiv A a f ≠ 0) : Point T :=
  (pointAlgEquiv T).symm (extendHom (T := T) f (pointAlgEquiv A a) hf)

/-- The produced point lies over the identical source point, not only matching coordinates. -/
theorem extendedPoint_to_base (a : Point A) (hf : pointAlgEquiv A a f ≠ 0) :
    complexPointMap (Spec.algebraMap ℂ T) (Spec.algebraMap ℂ A)
      (specAlgHom (localizationMap (T := T)))
      (specAlgHom_over (localizationMap (T := T))) (extendedPoint f a hf) = a := by
  apply (pointAlgEquiv A).injective
  rw [pointAlgEquiv_natural]
  change ((pointAlgEquiv T) ((pointAlgEquiv T).symm
    (extendHom (T := T) f (pointAlgEquiv A a) hf))).comp _ = _
  rw [Equiv.apply_symm_apply]
  apply AlgHom.ext
  intro x
  change extendHom (T := T) f (pointAlgEquiv A a) hf (algebraMap A T x) = _
  exact extendHom_base (T := T) f (pointAlgEquiv A a) hf x

/-- The actual image of Spec of the localization on complex points is the exact principal domain. -/
theorem localization_point_range :
    Set.range (complexPointMap (Spec.algebraMap ℂ T) (Spec.algebraMap ℂ A)
      (specAlgHom (localizationMap (T := T)))
      (specAlgHom_over (localizationMap (T := T)))) = principalDomain f := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    rw [mem_principalDomain_iff, pointAlgEquiv_natural]
    change pointAlgEquiv T b (algebraMap A T f) ≠ 0
    exact ((IsLocalization.Away.algebraMap_isUnit (S := T) f).map
      (pointAlgEquiv T b).toRingHom).ne_zero
  · intro ha
    have hf := (mem_principalDomain_iff f a).mp ha
    exact ⟨extendedPoint (T := T) f a hf, extendedPoint_to_base f a hf⟩

/-- Fraction evaluation follows from its actual multiplication equation, on the nonzero domain. -/
theorem extendHom_fraction (ε : A →ₐ[ℂ] ℂ) (hf : ε f ≠ 0)
    (s : T) (b : A) (k : ℕ)
    (hs : s * algebraMap A T (f ^ k) = algebraMap A T b) :
    extendHom (T := T) f ε hf s = ε b / (ε f) ^ k := by
  apply (eq_div_iff (pow_ne_zero k hf)).mpr
  have h := congrArg (extendHom (T := T) f ε hf) hs
  simpa only [map_mul, extendHom_base, map_pow] using h

/-- A concrete localization fraction; no chosen denominator vanishes in an admitted point. -/
def fraction (b : A) (k : ℕ) : T :=
  algebraMap A T b * (IsLocalization.Away.invSelf f : T) ^ k

omit [Algebra ℂ A] [Algebra ℂ T] [IsScalarTower ℂ A T] in
/-- The displayed concrete fraction satisfies the required actual algebraic identity. -/
theorem fraction_spec (b : A) (k : ℕ) :
    fraction (T := T) f b k * algebraMap A T (f ^ k) = algebraMap A T b := by
  have hu : (IsLocalization.Away.invSelf f : T) * algebraMap A T f = 1 := by
    rw [mul_comm, IsLocalization.Away.mul_invSelf]
  rw [fraction, map_pow, mul_assoc, ← mul_pow, hu, one_pow, mul_one]

/-- The actual concrete fraction has the stated value on the actual principal domain. -/
theorem fraction_evaluation (ε : A →ₐ[ℂ] ℂ) (hf : ε f ≠ 0) (b : A) (k : ℕ) :
    extendHom (T := T) f ε hf (fraction (T := T) f b k) = ε b / (ε f) ^ k :=
  extendHom_fraction f ε hf _ b k (fraction_spec f b k)

variable {B : Type} [CommRing B] [Algebra ℂ B]

/-- A genuine localization-valued algebra map induces the same actual target scheme point. -/
def localizedTargetPoint (φ : B →ₐ[ℂ] T) (a : Point A)
    (hf : pointAlgEquiv A a f ≠ 0) : Point B :=
  complexPointMap (Spec.algebraMap ℂ T) (Spec.algebraMap ℂ B)
    (specAlgHom φ) (specAlgHom_over φ) (extendedPoint f a hf)

/-- Naturality for every target element with an actual given fraction representation. -/
theorem fraction_naturality (φ : B →ₐ[ℂ] T) (a : Point A)
    (hf : pointAlgEquiv A a f ≠ 0) (q : B) (b : A) (k : ℕ)
    (hq : φ q * algebraMap A T (f ^ k) = algebraMap A T b) :
    pointAlgEquiv B (localizedTargetPoint f φ a hf) q =
      pointAlgEquiv A a b / (pointAlgEquiv A a f) ^ k := by
  unfold localizedTargetPoint extendedPoint
  rw [pointAlgEquiv_natural, Equiv.apply_symm_apply]
  exact extendHom_fraction f (pointAlgEquiv A a) hf (φ q) b k hq

/-- Canonical fraction naturality for every target element, with the representation produced. -/
theorem canonical_fraction_naturality (φ : B →ₐ[ℂ] T) (a : Point A)
    (hf : pointAlgEquiv A a f ≠ 0) (q : B) :
    pointAlgEquiv B (localizedTargetPoint f φ a hf) q =
      pointAlgEquiv A a (IsLocalization.Away.sec f (φ q)).1 /
        (pointAlgEquiv A a f) ^ (IsLocalization.Away.sec f (φ q)).2 :=
  fraction_naturality f φ a hf q _ _ (IsLocalization.Away.sec_spec f (φ q))

end Localization
end AlgebraicGeometry.AffineComplexCoordinates
end

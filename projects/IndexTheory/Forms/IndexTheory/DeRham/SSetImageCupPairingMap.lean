import IndexTheory.DeRham.SSetImageCupPairing
import IndexTheory.DeRham.SSetRelativeKroneckerMap
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-! # Naturality of the cup pairing on the image of relative cohomology -/

noncomputable section

open CategoryTheory

namespace IndexTheory.DeRham

universe u

variable {P Q R : SSetPair.{u}}

/-- Actual absolute pullback restricts to the images of relative cohomology. -/
def ssetImageCohomologyPullback (φ : P ⟶ Q) (k : ℕ) :
    (ssetRelativeToAbsoluteCohomology Q k).range →ₗ[ℝ]
      (ssetRelativeToAbsoluteCohomology P k).range :=
  (ssetCohomologyPullback φ.hom.right k).restrict fun x hx => by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨ssetRelativeCohomologyPullback φ k a,
      ssetRelativeToAbsoluteCohomology_natural φ k a⟩

@[simp] theorem ssetImageCohomologyPullback_coe (φ : P ⟶ Q) (k : ℕ)
    (x : (ssetRelativeToAbsoluteCohomology Q k).range) :
    (ssetImageCohomologyPullback φ k x : ssetCohomology P.right k) =
      ssetCohomologyPullback φ.hom.right k x := rfl

@[simp] theorem ssetImageCohomologyPullback_id (k : ℕ)
    (x : (ssetRelativeToAbsoluteCohomology P k).range) :
    ssetImageCohomologyPullback (𝟙 P) k x = x := by
  apply Subtype.ext
  exact ssetCohomologyPullback_id k x.val

theorem ssetImageCohomologyPullback_comp (φ : P ⟶ Q) (ψ : Q ⟶ R) (k : ℕ)
    (x : (ssetRelativeToAbsoluteCohomology R k).range) :
    ssetImageCohomologyPullback (φ ≫ ψ) k x =
      ssetImageCohomologyPullback φ k (ssetImageCohomologyPullback ψ k x) := by
  apply Subtype.ext
  exact ssetCohomologyPullback_comp φ.hom.right ψ.hom.right k x.val

@[simp] theorem ssetImageCohomologyPullback_rangeRestrict (φ : P ⟶ Q) (k : ℕ)
    (x : ssetRelativeCohomology Q k) :
    ssetImageCohomologyPullback φ k ((ssetRelativeToAbsoluteCohomology Q k).rangeRestrict x) =
      (ssetRelativeToAbsoluteCohomology P k).rangeRestrict
        (ssetRelativeCohomologyPullback φ k x) := by
  apply Subtype.ext
  exact (ssetRelativeToAbsoluteCohomology_natural φ k x).symm

/-- Pullback preserves the relative pairing against the pushed-forward homology class. -/
theorem ssetRelativeCupPairing_pullback (φ : P ⟶ Q) (k : ℕ)
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k))
    (x y : ssetRelativeCohomology Q k) :
    ssetRelativeCupPairing P k c (ssetRelativeCohomologyPullback φ k x)
        (ssetRelativeCohomologyPullback φ k y) =
      ssetRelativeCupPairing Q k
        (SSetPair.homologyMap φ (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k) c) x y := by
  rw [ssetRelativeCupPairing_apply, ssetRelativeCupPairing_apply,
    ssetRelativeToAbsoluteCohomology_natural, ← ssetRelativeCohomologyPullback_cup,
    ssetRelativeKroneckerPairing_pullback]

/-- The actual cup pairing on the image of relative cohomology is natural for maps of pairs. -/
theorem ssetImageCupPairing_pullback (φ : P ⟶ Q) (k : ℕ)
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k))
    (x y : (ssetRelativeToAbsoluteCohomology Q k).range) :
    ssetImageCupPairing P k c (ssetImageCohomologyPullback φ k x)
        (ssetImageCohomologyPullback φ k y) =
      ssetImageCupPairing Q k
        (SSetPair.homologyMap φ (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k) c) x y := by
  rcases x with ⟨_, a, rfl⟩
  rcases y with ⟨_, b, rfl⟩
  change ssetImageCupPairing P k c
      (ssetImageCohomologyPullback φ k ((ssetRelativeToAbsoluteCohomology Q k).rangeRestrict a))
      (ssetImageCohomologyPullback φ k ((ssetRelativeToAbsoluteCohomology Q k).rangeRestrict b)) =
    ssetImageCupPairing Q k
      (SSetPair.homologyMap φ (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k) c)
      ((ssetRelativeToAbsoluteCohomology Q k).rangeRestrict a)
      ((ssetRelativeToAbsoluteCohomology Q k).rangeRestrict b)
  rw [ssetImageCohomologyPullback_rangeRestrict, ssetImageCohomologyPullback_rangeRestrict,
    ssetImageCupPairing_rangeRestrict, ssetImageCupPairing_rangeRestrict]
  exact ssetRelativeCupPairing_pullback φ k c a b

/-- An isomorphism of pairs induces the canonical equivalence on the cohomology images. -/
def ssetImageCohomologyEquiv (e : P ≅ Q) (k : ℕ) :
    (ssetRelativeToAbsoluteCohomology Q k).range ≃ₗ[ℝ]
      (ssetRelativeToAbsoluteCohomology P k).range :=
  { ssetImageCohomologyPullback e.hom k with
    invFun := ssetImageCohomologyPullback e.inv k
    left_inv := fun x => by
      change ssetImageCohomologyPullback e.inv k (ssetImageCohomologyPullback e.hom k x) = x
      rw [← ssetImageCohomologyPullback_comp, e.inv_hom_id, ssetImageCohomologyPullback_id]
    right_inv := fun x => by
      change ssetImageCohomologyPullback e.hom k (ssetImageCohomologyPullback e.inv k x) = x
      rw [← ssetImageCohomologyPullback_comp, e.hom_inv_id, ssetImageCohomologyPullback_id] }

@[simp] theorem ssetImageCohomologyEquiv_apply (e : P ≅ Q) (k : ℕ)
    (x : (ssetRelativeToAbsoluteCohomology Q k).range) :
    ssetImageCohomologyEquiv e k x = ssetImageCohomologyPullback e.hom k x := rfl

@[simp] theorem ssetImageCohomologyEquiv_symm_apply (e : P ≅ Q) (k : ℕ)
    (x : (ssetRelativeToAbsoluteCohomology P k).range) :
    (ssetImageCohomologyEquiv e k).symm x = ssetImageCohomologyPullback e.inv k x := rfl

/-- The image pairings are isometric under an isomorphism of pairs and its actual class map. -/
def ssetImageCupPairingIsometry (e : P ≅ Q) (k : ℕ)
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k)) :
    LinearMap.BilinForm.IsometryEquiv
      (ssetImageCupPairing Q k
        (SSetPair.homologyMap e.hom (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k) c))
      (ssetImageCupPairing P k c) :=
  { ssetImageCohomologyEquiv e k with
    map_app' := fun x y => ssetImageCupPairing_pullback e.hom k c x y }

@[simp] theorem ssetImageCupPairingIsometry_apply (e : P ≅ Q) (k : ℕ)
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k))
    (x : (ssetRelativeToAbsoluteCohomology Q k).range) :
    ssetImageCupPairingIsometry e k c x = ssetImageCohomologyPullback e.hom k x := rfl

@[simp] theorem ssetImageCupPairingIsometry_symm_apply (e : P ≅ Q) (k : ℕ)
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k))
    (x : (ssetRelativeToAbsoluteCohomology P k).range) :
    (ssetImageCupPairingIsometry e k c).symm x = ssetImageCohomologyPullback e.inv k x := rfl

end IndexTheory.DeRham

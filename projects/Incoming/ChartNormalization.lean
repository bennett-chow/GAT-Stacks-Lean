/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import ClearCoordinates
import RelativeProjective
import Mathlib.RingTheory.Localization.Away.Basic

/-! # A projective chart as normalized homogeneous coordinates

A map from the chart ring to a field sends a homogeneous fraction
p / X_b^n to p evaluated at the ratios X_i / X_b. Conversely, a tuple
at which a linear form evaluates to one defines a map on that chart.
-/

noncomputable section

open MvPolynomial HomogeneousLocalization

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R K ι : Type} [CommRing R] [CommRing K]

abbrev chartScalar (b : ι) : R →+* Away (homogeneousSubmodule ι R) (X b) :=
  (fromZeroRingHom (homogeneousSubmodule ι R) _).comp (relativeConstants ι R)

abbrev chartRatio (R : Type) [CommRing R] (b i : ι) :
    Away (homogeneousSubmodule ι R) (X b) :=
  Away.isLocalizationElem (𝒜 := homogeneousSubmodule ι R) (isHomogeneous_X R b)
    (isHomogeneous_X R i)

theorem chartRatio_self (b : ι) : chartRatio R b b = 1 := by
  apply val_injective
  let D := (⟨(X b : MvPolynomial ι R) ^ 1, 1, rfl⟩ : Submonoid.powers (X b))
  rw [val_one]
  change Localization.mk ((X b : MvPolynomial ι R) ^ 1) D = 1
  exact Localization.mk_self D

/-- Normalization is polynomial evaluation in the ring of ratios. -/
theorem chartRatio_fraction (b : ι) (n : ℕ) (p : MvPolynomial ι R)
    (hp : p ∈ homogeneousSubmodule ι R (n • (1 : ℕ))) :
    Away.mk (homogeneousSubmodule ι R) (isHomogeneous_X R b) n p hp =
      p.eval₂ (chartScalar b) (chartRatio R b) := by
  have hp' : p.IsHomogeneous n := by
    simpa only [smul_eq_mul, mul_one, mem_homogeneousSubmodule] using hp
  let D := (⟨X b, 1, pow_one _⟩ : Submonoid.powers (X b : MvPolynomial ι R))
  let A := Away (homogeneousSubmodule ι R) (X b)
  let L := Localization.Away (X b : MvPolynomial ι R)
  let j := algebraMap A L
  let φ := algebraMap (MvPolynomial ι R) L
  have ratio : (fun i => j (chartRatio R b i)) = fun i => Localization.mk 1 D * φ (X i) := by
    funext i
    change Localization.mk ((X i : MvPolynomial ι R) ^ 1)
      (⟨X b ^ 1, 1, rfl⟩ : Submonoid.powers (X b)) =
      Localization.mk 1 D * Localization.mk (X i) 1
    rw [Localization.mk_mul, one_mul, mul_one, pow_one]
    congr 1
    exact Subtype.ext (pow_one _)
  have scalar : j.comp (chartScalar b) = φ.comp C := rfl
  apply (show Function.Injective j from val_injective _)
  rw [hom_eval₂, ratio, scalar, homogeneous_eval_scale _ _ _ hp', ← hom_eval₂, eval₂_eta]
  change Localization.mk p (⟨X b ^ n, n, rfl⟩ : Submonoid.powers (X b)) =
    Localization.mk 1 D ^ n * Localization.mk p 1
  rw [Localization.mk_pow, Localization.mk_mul, one_pow, one_mul, mul_one]
  rfl

/-- Evaluation on the homogeneous localization when its distinguished
linear form takes the normalized value one. -/
def chartEvaluation (φ : R →+* K) (u : ι → K) (f : MvPolynomial ι R)
    (hf : eval₂Hom φ u f = 1) : Away (homogeneousSubmodule ι R) f →+* K :=
  (Localization.awayLift (eval₂Hom φ u) f (hf.symm ▸ isUnit_one)).comp
    (algebraMap _ (Localization.Away f))

theorem chartEvaluation_mk (φ : R →+* K) (u : ι → K) (f : MvPolynomial ι R)
    (hf : eval₂Hom φ u f = 1) (hf' : f ∈ homogeneousSubmodule ι R 1)
    (n : ℕ) (p : MvPolynomial ι R) (hp : p ∈ homogeneousSubmodule ι R (n • (1 : ℕ))) :
    chartEvaluation φ u f hf (Away.mk _ hf' n p hp) = eval₂Hom φ u p := by
  have h := Localization.awayLift_mk (eval₂Hom φ u) f p 1 (by rw [hf, one_mul]) n
  exact h.trans (by rw [one_pow, mul_one])

theorem chartEvaluation_C (φ : R →+* K) (u : ι → K) (f : MvPolynomial ι R)
    (hf : eval₂Hom φ u f = 1) (x : R) :
    chartEvaluation φ u f hf
      (fromZeroRingHom (homogeneousSubmodule ι R) _ (relativeConstants ι R x)) = φ x := by
  change Localization.awayLift (eval₂Hom φ u) f (hf.symm ▸ isUnit_one)
    (algebraMap (MvPolynomial ι R) (Localization.Away f) (C x)) = φ x
  rw [Localization.awayLift, IsLocalization.Away.lift_eq, eval₂Hom_C]

end MMPCheck

end

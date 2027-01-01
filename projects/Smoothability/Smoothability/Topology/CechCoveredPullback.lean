/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechContinuousCohomology

/-! # Pullback of actual continuous Čech cochains under maps of covered spaces -/

public section
noncomputable section
open CategoryTheory

universe u

namespace Smoothability
variable {X Y ι κ : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (U : ι → Set X) (V : κ → Set Y) (f : C(X, Y)) (r : ι → κ)
  (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))

/-- The original continuous map restricted to the intersections selected by the cover map. -/
@[expose] def cechCoveredOverlapMap {n : ℕ} (a : Fin (n + 1) → ι) :
    C(cechOverlap U a, cechOverlap V (r ∘ a)) :=
  ⟨fun x => ⟨f x.1, fun i => hf (a i) (x.2 i)⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Pull back the coefficient functions on the original cover intersections. -/
@[expose] def cechCoveredPullback {A : Type*} [TopologicalSpace A] (n : ℕ)
    (c : CechContinuousCochain V A n) : CechContinuousCochain U A n :=
  fun a => ⟨fun x => c (r ∘ a) (cechCoveredOverlapMap U V f r hf a x),
    (c (r ∘ a)).continuous.comp (cechCoveredOverlapMap U V f r hf a).continuous⟩

/-- Restriction in tuple positions commutes with pullback of the actual covered space. -/
theorem cechCoveredPullback_restrict {A : Type*} [TopologicalSpace A] {n m : ℕ}
    (θ : Fin (n + 1) → Fin (m + 1)) (c : CechContinuousCochain V A n) :
    cechCoveredPullback U V f r hf m (cechContinuousPullback V θ c) =
      cechContinuousPullback U θ (cechCoveredPullback U V f r hf n c) := rfl

variable {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]

/-- Pullback on the original continuous coefficient functions is linear. -/
@[expose] def cechCoveredPullbackLinear (n : ℕ) :
    CechContinuousCochain V A n →ₗ[R] CechContinuousCochain U A n where
  toFun := cechCoveredPullback U V f r hf n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pullback commutes with the actual alternating Čech differential. -/
theorem cechCoveredPullbackLinear_differential (n : ℕ) (c : CechContinuousCochain V A n) :
    cechCoveredPullbackLinear (R := R) U V f r hf (n + 1)
      (cechContinuousDifferential (R := R) V n c) =
        cechContinuousDifferential (R := R) U n
          (cechCoveredPullbackLinear (R := R) U V f r hf n c) := by
  rw [cechContinuousDifferential_eq_sum, map_sum, cechContinuousDifferential_eq_sum]
  simp only [map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1

/-- The actual map of covered spaces induces a morphism of the full continuous Čech complexes. -/
@[expose] def cechCoveredCochainMap :
    cechContinuousComplex (R := R) (A := A) V ⟶ cechContinuousComplex (R := R) (A := A) U :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (cechCoveredPullbackLinear U V f r hf n))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact (cechCoveredPullbackLinear_differential U V f r hf n c).symm)

/-- The map on continuous Čech cohomology induced by the original map of covered spaces. -/
@[expose] def cechCoveredCohomologyMap (n : ℕ) :
    CechContinuousCohomology (R := R) (A := A) V n ⟶
      CechContinuousCohomology (R := R) (A := A) U n :=
  HomologicalComplex.homologyMap (cechCoveredCochainMap U V f r hf) n

end Smoothability

/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechCoveredPullback

/-! # Pullback of actual continuous Čech cocycles and their cohomology classes -/

public section
noncomputable section
open CategoryTheory

universe u

namespace Smoothability
variable {X Y ι κ R A : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]
  (U : ι → Set X) (V : κ → Set Y) (f : C(X, Y)) (r : ι → κ)
  (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))

/-- Pullback restricts to the actual kernels defining continuous Čech cocycles. -/
@[expose] def cechCoveredCocyclesMap (n : ℕ) :
    CechContinuousCocycles (R := R) (A := A) V n →ₗ[R]
      CechContinuousCocycles (R := R) (A := A) U n :=
  (cechCoveredPullbackLinear (R := R) (A := A) U V f r hf n).comp
      (CechContinuousCocycles V n).subtype |>.codRestrict _ (by
        intro c
        let φ := cechCoveredCochainMap (R := R) (A := A) U V f r hf
        have h := ConcreteCategory.congr_hom (φ.comm n (n + 1)) c.1
        exact h.trans ((congrArg (fun z => φ.f (n + 1) z) c.2).trans (map_zero _)))


/-- The induced homology map takes a cocycle class to the class of its actual pullback. -/
theorem cechCoveredCohomologyMap_class (n : ℕ)
    (c : CechContinuousCocycles (R := R) (A := A) V n) :
    cechCoveredCohomologyMap (R := R) U V f r hf n (cechContinuousClass V n c) =
      cechContinuousClass U n (cechCoveredCocyclesMap U V f r hf n c) := by
  exact HomologicalComplex.homologyMap_moduleCatHomologyClass
    (CochainComplex.next ℕ n) (CechContinuousCocycles V n).subtype (fun c => c.2)
    (cechCoveredCochainMap U V f r hf) (CechContinuousCocycles U n).subtype
    (fun c => c.2) (cechCoveredCocyclesMap U V f r hf n) (fun _ => rfl) c

end Smoothability

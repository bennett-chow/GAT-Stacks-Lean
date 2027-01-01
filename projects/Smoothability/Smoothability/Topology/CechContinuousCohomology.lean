/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechContinuousCochain
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-! # Classes of actual continuous Čech cocycles

Cohomology is the homology of the full alternating restriction complex. Its zero-class criterion
produces an actual continuous cochain primitive on all intersections of the same family.
-/

public section
noncomputable section
open CategoryTheory

namespace Smoothability
variable {X ι R A : Type*} [TopologicalSpace X]
  [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]
  (U : ι → Set X)

/-- Continuous Čech cocycles are the kernel of the actual alternating differential. -/
abbrev CechContinuousCocycles (n : ℕ) :=
  LinearMap.ker ((cechContinuousComplex (R := R) (A := A) U).d n (n + 1)).hom

/-- The fixed-family Čech cohomology of the continuous coefficient presheaf. -/
abbrev CechContinuousCohomology (n : ℕ) :=
  (cechContinuousComplex (R := R) (A := A) U).homology n

/-- The actual cohomology class of a continuous Čech cocycle. -/
@[expose] def cechContinuousClass (n : ℕ) :
    CechContinuousCocycles (R := R) (A := A) U n →ₗ[R]
      CechContinuousCohomology (R := R) (A := A) U n :=
  (cechContinuousComplex (R := R) (A := A) U).moduleCatHomologyClass
    (CochainComplex.next ℕ n) (CechContinuousCocycles U n).subtype (fun c => c.2)

/-- Every fixed-family cohomology class has an actual continuous cocycle representative. -/
theorem cechContinuousClass_surjective (n : ℕ) :
    Function.Surjective (cechContinuousClass (R := R) (A := A) U n) :=
  (cechContinuousComplex (R := R) (A := A) U).moduleCatHomologyClass_surjective
    (CochainComplex.next ℕ n) (CechContinuousCocycles U n).subtype (fun c => c.2)
    (fun c hc => ⟨⟨c, hc⟩, rfl⟩)

/-- In positive degree, a continuous Čech cocycle has zero class exactly when it is the
alternating restriction of a continuous cochain on the preceding intersections. -/
theorem cechContinuousClass_eq_zero_iff (n : ℕ)
    (c : CechContinuousCocycles (R := R) (A := A) U (n + 1)) :
    cechContinuousClass U (n + 1) c = 0 ↔
      ∃ b : CechContinuousCochain U A n,
        (cechContinuousComplex (R := R) (A := A) U).d n (n + 1) b = c.1 :=
  (cechContinuousComplex (R := R) (A := A) U).moduleCatHomologyClass_eq_zero_iff
    (CochainComplex.next ℕ (n + 1)) (CechContinuousCocycles U (n + 1)).subtype
    (fun c => c.2) (CochainComplex.prev_nat_succ n) c

/-- Two positive-degree cocycles give the same class exactly when their difference is a
continuous Čech coboundary on the original family. -/
theorem cechContinuousClass_eq_iff (n : ℕ)
    (c d : CechContinuousCocycles (R := R) (A := A) U (n + 1)) :
    cechContinuousClass U (n + 1) c = cechContinuousClass U (n + 1) d ↔
      ∃ b : CechContinuousCochain U A n,
        (cechContinuousComplex (R := R) (A := A) U).d n (n + 1) b = c.1 - d.1 := by
  rw [← sub_eq_zero, ← map_sub, cechContinuousClass_eq_zero_iff]
  rfl

end Smoothability

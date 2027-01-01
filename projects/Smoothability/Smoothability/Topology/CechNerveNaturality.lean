/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechNerveCochain

/-! # Restriction of cochains and the actual Čech nerve maps -/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace Opposite
open scoped Simplicial

universe u

namespace Smoothability
variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)

/-- Reindex the components of the actual Čech nerve by an arbitrary map of tuple positions. -/
@[expose] def cechNerveMap {n m : ℕ} (θ : Fin (n + 1) → Fin (m + 1)) :
    CechNerveSpace U m ⟶ CechNerveSpace U n :=
  WidePullback.lift (cechNerveBase U m) (fun i => cechNerveComponent U m (θ i))
    (fun i => WidePullback.π_arrow _ (θ i))

/-- Reindexing the nerve preserves its original ambient point. -/
theorem cechNerveMap_base {n m : ℕ} (θ : Fin (n + 1) → Fin (m + 1))
    (x : CechNerveSpace U m) :
    cechNerveBase U n (cechNerveMap U θ x) = cechNerveBase U m x :=
  ConcreteCategory.congr_hom (WidePullback.lift_base _ _ _ _) x

/-- Each component of the reindexed nerve point is exactly the specified original component. -/
theorem cechNerveMap_component {n m : ℕ} (θ : Fin (n + 1) → Fin (m + 1))
    (i : Fin (n + 1)) (x : CechNerveSpace U m) :
    cechNerveComponent U n i (cechNerveMap U θ x) = cechNerveComponent U m (θ i) x :=
  ConcreteCategory.congr_hom (WidePullback.lift_π _ _ _ _ _) x

/-- Deleting a tuple position is exactly the face map of the original topological Čech nerve. -/
theorem cechNerveMap_succAbove (n : ℕ) (i : Fin (n + 2)) :
    cechNerveMap U i.succAbove = (TauCeti.TopCat.openCoverArrow U).cechNerve.δ i := rfl

private theorem cochain_evaluation_congr {Y κ A : Type*} [TopologicalSpace Y]
    [TopologicalSpace A] (V : κ → Set Y) {n : ℕ} (c : CechContinuousCochain V A n)
    {a b : Fin (n + 1) → κ} (h : a = b) (x : cechOverlap V a) (y : cechOverlap V b)
    (hxy : x.1 = y.1) : c a x = c b y := by
  cases h
  exact congrArg (c a) (Subtype.ext hxy)

/-- Cochain restriction is exactly pullback along the corresponding map of actual nerve spaces. -/
theorem cechNerveCochainValue_pullback {A : Type*} [TopologicalSpace A] {n m : ℕ}
    (θ : Fin (n + 1) → Fin (m + 1))
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) (x : CechNerveSpace U m) :
    cechNerveCochainValue U n c (cechNerveMap U θ x) =
      cechNerveCochainValue U m (cechContinuousPullback (fun i => (U i : Set X)) θ c) x := by
  apply cochain_evaluation_congr (fun i => (U i : Set X)) c
  · exact funext fun i => congrArg Sigma.fst (cechNerveMap_component U θ i x)
  · exact cechNerveMap_base U θ x

/-- The actual Čech differential becomes the alternating sum of the original nerve face maps. -/
theorem cechNerveCochainValue_differential {R A : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul R A] (n : ℕ)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) (x : CechNerveSpace U (n + 1)) :
    cechNerveCochainValue U (n + 1)
      (cechContinuousDifferential (R := R) (fun i => (U i : Set X)) n c) x =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          cechNerveCochainValue U n c ((TauCeti.TopCat.openCoverArrow U).cechNerve.δ i x) := by
  change (cechContinuousComplex (R := R) (A := A) (fun i => (U i : Set X))).d n (n + 1)
    c (fun i => (cechNerveComponent U (n + 1) i x).1)
      ⟨cechNerveBase U (n + 1) x, fun i => cechNerveBase_mem U (n + 1) i x⟩ = _
  rw [cechContinuousComplex_d_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact (cechNerveCochainValue_pullback U i.succAbove c x).symm

end Smoothability

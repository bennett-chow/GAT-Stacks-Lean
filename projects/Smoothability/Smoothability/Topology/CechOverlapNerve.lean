/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechNerveCochain

/-! # The original intersections as actual Čech nerve points -/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace

universe u

namespace Smoothability
variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)

/-- Send a point of the original intersection to the corresponding actual Čech nerve point. -/
@[expose] def cechOverlapToNerve {n : ℕ} (a : Fin (n + 1) → ι) :
    TopCat.of (cechOverlap (fun i => (U i : Set X)) a) ⟶ CechNerveSpace U n :=
  WidePullback.lift (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (fun i => TopCat.ofHom ⟨fun x => ⟨a i, ⟨x.1, x.2 i⟩⟩,
      continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)⟩)
    (fun i => by
      ext x
      exact TauCeti.TopCat.openCoverMap_apply U _)

/-- The actual nerve construction retains the original ambient point. -/
theorem cechOverlapToNerve_base {n : ℕ} (a : Fin (n + 1) → ι)
    (x : cechOverlap (fun i => (U i : Set X)) a) :
    cechNerveBase U n (cechOverlapToNerve U a x) = x.1 := by
  have h : cechOverlapToNerve U a ≫ cechNerveBase U n =
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :=
    WidePullback.lift_base _ _ _ _
  exact ConcreteCategory.congr_hom h x

/-- Each actual nerve component retains the specified original cover index and point. -/
theorem cechOverlapToNerve_component {n : ℕ} (a : Fin (n + 1) → ι)
    (x : cechOverlap (fun i => (U i : Set X)) a) (i : Fin (n + 1)) :
    cechNerveComponent U n i (cechOverlapToNerve U a x) = ⟨a i, ⟨x.1, x.2 i⟩⟩ := by
  have h : cechOverlapToNerve U a ≫ cechNerveComponent U n i =
      TopCat.ofHom ⟨fun y => ⟨a i, ⟨y.1, y.2 i⟩⟩,
        continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)⟩ :=
    WidePullback.lift_π _ _ _ _ _
  exact ConcreteCategory.congr_hom h x

private theorem evaluation_congr {Y κ A : Type*} [TopologicalSpace Y]
    [TopologicalSpace A] (V : κ → Set Y) {n : ℕ} (c : CechContinuousCochain V A n)
    {a b : Fin (n + 1) → κ} (h : a = b) (x : cechOverlap V a) (y : cechOverlap V b)
    (hxy : x.1 = y.1) : c a x = c b y := by
  cases h
  exact congrArg (c a) (Subtype.ext hxy)

/-- Nerve evaluation recovers every value of the original continuous intersection cochain. -/
theorem cechNerveCochainValue_overlap {A : Type*} [TopologicalSpace A] {n : ℕ}
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) (a : Fin (n + 1) → ι)
    (x : cechOverlap (fun i => (U i : Set X)) a) :
    cechNerveCochainValue U n c (cechOverlapToNerve U a x) = c a x := by
  apply evaluation_congr (fun i => (U i : Set X)) c
  · exact funext fun i => congrArg Sigma.fst (cechOverlapToNerve_component U a x i)
  · exact cechOverlapToNerve_base U a x

end Smoothability

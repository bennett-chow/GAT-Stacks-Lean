/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechCoveredPullback
public import Smoothability.Topology.CechNerveCochain

/-! # Maps of covered spaces on the original topological Čech nerves -/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace Opposite
open scoped Simplicial

universe u

namespace Smoothability
variable {X Y : TopCat.{u}} {ι κ : Type u} (U : ι → Opens X) (V : κ → Opens Y)
  (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))

/-- The original map of covered spaces as a map of cover arrows, with exposed point maps. -/
@[expose] def cechCoveredArrowMap :
    TauCeti.TopCat.openCoverArrow U ⟶ TauCeti.TopCat.openCoverArrow V where
  left := TopCat.ofHom ⟨fun p => ⟨r p.1, ⟨f p.2.1, hf p.1 p.2.2⟩⟩, by
    apply continuous_sigma
    intro i
    simpa only [Function.comp_def] using
      (continuous_sigmaMk (i := r i)).comp
        ((f.hom.continuous.comp continuous_subtype_val).subtype_mk (fun a => hf i a.2))⟩
  right := f
  w := by
    ext p
    change TauCeti.TopCat.openCoverMap V ⟨r p.1, ⟨f p.2.1, hf p.1 p.2.2⟩⟩ =
      f (TauCeti.TopCat.openCoverMap U p)
    rw [TauCeti.TopCat.openCoverMap_apply, TauCeti.TopCat.openCoverMap_apply]

/-- The map of actual nerve spaces induced by the given map of covered spaces. -/
@[expose] def cechCoveredNerveMap (n : ℕ) : CechNerveSpace U n ⟶ CechNerveSpace V n :=
  (Arrow.mapCechNerve (cechCoveredArrowMap U V f r hf)).app (op ⦋n⦌)

/-- The map of nerves lies over the original continuous map of bases. -/
theorem cechCoveredNerveMap_base (n : ℕ) (x : CechNerveSpace U n) :
    cechNerveBase V n (cechCoveredNerveMap U V f r hf n x) = f (cechNerveBase U n x) := by
  have h : cechCoveredNerveMap U V f r hf n ≫ cechNerveBase V n = cechNerveBase U n ≫ f := by
    exact WidePullback.lift_base _ _ _ _
  exact ConcreteCategory.congr_hom h x

/-- Each nerve component is sent through the actual map of cover members. -/
theorem cechCoveredNerveMap_component (n : ℕ) (i : Fin (n + 1)) (x : CechNerveSpace U n) :
    cechNerveComponent V n i (cechCoveredNerveMap U V f r hf n x) =
      (cechCoveredArrowMap U V f r hf).left (cechNerveComponent U n i x) := by
  have h : cechCoveredNerveMap U V f r hf n ≫ cechNerveComponent V n i =
      cechNerveComponent U n i ≫ (cechCoveredArrowMap U V f r hf).left :=
    WidePullback.lift_π _ _ _ _ _
  exact ConcreteCategory.congr_hom h x

/-- The chosen cover indices change by the specified refinement map. -/
theorem cechCoveredNerveMap_index (n : ℕ) (i : Fin (n + 1)) (x : CechNerveSpace U n) :
    (cechNerveComponent V n i (cechCoveredNerveMap U V f r hf n x)).1 =
      r (cechNerveComponent U n i x).1 := by
  rw [cechCoveredNerveMap_component, cechCoveredArrowMap]
  rfl

private theorem evaluation_congr {Z τ A : Type*} [TopologicalSpace Z]
    [TopologicalSpace A] (W : τ → Set Z) {n : ℕ} (c : CechContinuousCochain W A n)
    {a b : Fin (n + 1) → τ} (h : a = b) (x : cechOverlap W a) (y : cechOverlap W b)
    (hxy : x.1 = y.1) : c a x = c b y := by
  cases h
  exact congrArg (c a) (Subtype.ext hxy)

/-- Pullback of the original continuous cochain is evaluation after the original map of nerves. -/
theorem cechNerveCochainValue_coveredPullback {A : Type u} [TopologicalSpace A] (n : ℕ)
    (c : CechContinuousCochain (fun j => (V j : Set Y)) A n) (x : CechNerveSpace U n) :
    cechNerveCochainValue V n c (cechCoveredNerveMap U V f r hf n x) =
      cechNerveCochainValue U n
        (cechCoveredPullback (fun i => (U i : Set X)) (fun j => (V j : Set Y))
          f.hom r hf n c) x := by
  apply evaluation_congr (fun j => (V j : Set Y)) c
  · exact funext fun i => cechCoveredNerveMap_index U V f r hf n i x
  · exact cechCoveredNerveMap_base U V f r hf n x

end Smoothability

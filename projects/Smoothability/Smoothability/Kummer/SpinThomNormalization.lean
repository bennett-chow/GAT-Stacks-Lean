/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Kummer.SpinThomMap
public import Smoothability.Topology.TrivialThomSquare
/-! # Normalization and square of the actual Spin-frame pullback Thom class. -/
public section
noncomputable section
open Bundle CategoryTheory Set TauCeti
open scoped Manifold
namespace Smoothability.Kummer
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)
local notation "S" => surfaceSpinBundleCore.TotalSpace
local notation "V" => Fin 4 → ℝ
local notation "R" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "T" => thomPair (ℂ × ℂ) (TangentSpace IR : Surface → Type)
local notation "P" => thomPair V (Bundle.Trivial S V)

theorem surfaceTangentThomClassFour_fiber_span (b : Surface) :
    Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap
      (fiberThomPairMap (ℂ × ℂ) (TangentSpace IR : Surface → Type) b) 4
      (modTwoTangentThomClassFour IR Surface (by simp)))) = ⊤ := by
  have h := (isThomClass_iff.mp
    (isThomClass_modTwoThomClass (ℂ × ℂ) (TangentSpace IR : Surface → Type))).2 b
  have hc (n m : ℕ) (hnm : n = m) (u : (T).singularCohomology R (ZMod 2) R n) :
      Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap
        (fiberThomPairMap (ℂ × ℂ) (TangentSpace IR : Surface → Type) b) m (hnm ▸ u))) = ⊤ ↔
      Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap
        (fiberThomPairMap (ℂ × ℂ) (TangentSpace IR : Surface → Type) b) n u)) = ⊤ := by
    subst m
    rfl
  exact (hc _ _ (by simp) _).mpr h

/-- The actual Spin-frame pullback retains the Thom generator on every original fibre. -/
theorem surfaceSpinTrivialThomMap_fiber_span (p : S) :
    Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap
      (fiberThomPairMap V (Bundle.Trivial S V) p) 4
      (TopPair.singularCohomologyMap («R» := R) (k := ZMod 2) (M := R)
          surfaceSpinTrivialThomMap 4
        (modTwoTangentThomClassFour IR Surface (by simp))))) = ⊤ := by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMap_comp_surfaceSpinTrivialThomMap, TopPair.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply]
  let C := TopPair.singularCohomologyFunctor R (ZMod 2) R 4
  let e := (C.mapIso (surfaceSpinFrameFiberIso p).op).toLinearEquiv
  let a : C.obj (Opposite.op (TopPair.ofSubset
      (X := TopCat.of (TangentSpace IR p.proj)) ({0}ᶜ : Set (TangentSpace IR p.proj)))) :=
    TopPair.singularCohomologyMap
    (fiberThomPairMap (ℂ × ℂ) (TangentSpace IR : Surface → Type) p.proj) 4
    (modTwoTangentThomClassFour IR Surface (by simp))
  change Submodule.span (ZMod 2) {e a} = ⊤
  have hs := Submodule.span_image_linearEquiv e (s := {a})
  simp only [Set.image_singleton] at hs
  rw [hs, Submodule.map_eq_top_iff]
  exact surfaceTangentThomClassFour_fiber_span p.proj

/-- The original tangent Thom class pulls back to the genuine trivial-bundle Thom class. -/
theorem surfaceSpinTrivialThomMap_isThomClass :
    IsThomClass («R» := R) (k := ZMod 2) (M := R) V (Bundle.Trivial S V)
      (cast (congrArg (fun n => ↥((P).singularCohomology R (ZMod 2) R n))
        (show 4 = Module.finrank ℝ V by simp)) (
        TopPair.singularCohomologyMap («R» := R) (k := ZMod 2) (M := R)
          surfaceSpinTrivialThomMap 4
          (modTwoTangentThomClassFour IR Surface (by simp)))) := by
  rw [isThomClass_iff]
  refine ⟨inferInstance, fun p => ?_⟩
  have hc (n m : ℕ) (hnm : n = m) (u : (P).singularCohomology R (ZMod 2) R m) :
      Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap
        (fiberThomPairMap V (Bundle.Trivial S V) p) n
          (cast (congrArg (fun j => ↥((P).singularCohomology R (ZMod 2) R j)) hnm.symm) u))) = ⊤ ↔
      Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap
        (fiberThomPairMap V (Bundle.Trivial S V) p) m u)) = ⊤ := by
    subst m
    rfl
  exact (hc _ _ (by simp) _).mpr (surfaceSpinTrivialThomMap_fiber_span p)

/-- The square of the actual tangent Thom class vanishes after pullback to the Spin frames. -/
theorem surfaceSpinTrivialThomMap_tangent_square_zero :
    TopPair.singularCohomologyMap surfaceSpinTrivialThomMap 6
      (relativeSqTwoFour T (modTwoTangentThomClassFour IR Surface (by simp))) = 0 := by
  rw [← relativeSqTwoFour_natural]
  have h := relativeSqTwoFour_eq_zero_of_isThomClass_trivial S V (by simp)
    _ surfaceSpinTrivialThomMap_isThomClass
  have hc (n m : ℕ) (hnm : n = m) (a : (P).singularCohomology R (ZMod 2) R m) :
      (hnm ▸ cast (congrArg (fun j => ↥((P).singularCohomology R (ZMod 2) R j))
        hnm.symm) a) = a := by
    subst m
    rfl
  rw [hc] at h
  exact h
end Smoothability.Kummer

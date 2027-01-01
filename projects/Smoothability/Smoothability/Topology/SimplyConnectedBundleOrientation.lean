/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Cover
public import Mathlib.Topology.Homotopy.Lifting

/-! # Orientations of vector bundles over simply connected bases

The original orientation covering admits a section by the genuine covering-space
lifting theorem. Prescribing one fibre orientation determines that section and
therefore the resulting actual vector-bundle orientation uniquely.
-/

public section
noncomputable section

open Bundle Module TauCeti

namespace Smoothability

variable {B : Type*} [TopologicalSpace B]
  [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι]

/-- Any specified orientation of one original fibre extends uniquely to an actual
continuous bundle orientation over a simply connected, locally path connected base. -/
theorem existsUnique_vectorBundleOrientation_of_simplyConnected
    (hι : Fintype.card ι = Module.finrank ℝ F)
    (x₀ : B) (o₀ : Orientation ℝ (E x₀) ι) :
    ∃! o : VectorBundleOrientation F E ι, o x₀ = o₀ := by
  let p₀ : VectorBundleOrientationCover F E ι := ⟨x₀, o₀⟩
  have hp := VectorBundleOrientationCover.isCoveringMap_proj (F := F) (E := E) hι
  obtain ⟨s, hs, hunique⟩ := hp.existsUnique_continuousMap_lifts
    (ContinuousMap.id B) x₀ p₀ rfl
  have hproj (x : B) : (s x).proj = x := congrFun hs.2 x
  let q (x : B) : Orientation ℝ (E x) ι := hproj x ▸ (s x).orientation
  have hq (x : B) : (⟨x, q x⟩ : VectorBundleOrientationCover F E ι) = s x := by
    have hkey (p : VectorBundleOrientationCover F E ι) (y : B) (h : p.proj = y) :
        (⟨y, h ▸ p.orientation⟩ : VectorBundleOrientationCover F E ι) = p := by
      subst h
      rfl
    exact hkey (s x) x (hproj x)
  let o : VectorBundleOrientation F E ι :=
    VectorBundleOrientation.ofContinuous q (s.continuous.congr (fun x => (hq x).symm))
  refine ⟨o, ?_, ?_⟩
  · change (VectorBundleOrientation.ofContinuous q _) x₀ = o₀
    rw [VectorBundleOrientation.coe_ofContinuous]
    apply VectorBundleOrientationCover.mk_eq_mk_iff.mp
    exact (hq x₀).trans hs.1
  · intro o' ho'
    let s' : C(B, VectorBundleOrientationCover F E ι) :=
      ⟨fun x => ⟨x, o' x⟩, o'.continuous_mk_cover hι⟩
    have hs' : s' x₀ = p₀ ∧ VectorBundleOrientationCover.proj ∘ s' = ContinuousMap.id B := by
      constructor
      · exact VectorBundleOrientationCover.mk_eq_mk_iff.mpr ho'
      · rfl
    have heq : s' = s := hunique s' hs'
    apply VectorBundleOrientation.ext
    intro x
    change o' x = (VectorBundleOrientation.ofContinuous q _) x
    rw [VectorBundleOrientation.coe_ofContinuous]
    apply VectorBundleOrientationCover.mk_eq_mk_iff.mp
    exact (congrArg (fun t : C(B, VectorBundleOrientationCover F E ι) => t x) heq).trans
      (hq x).symm

/-- Every finite-rank real vector bundle over a simply connected, locally path
connected base has an actual vector-bundle orientation. Rank zero is included. -/
theorem nonempty_vectorBundleOrientation_of_simplyConnected
    (hι : Fintype.card ι = Module.finrank ℝ F) :
    Nonempty (VectorBundleOrientation F E ι) := by
  classical
  let x : B := Classical.choice (inferInstance : Nonempty B)
  obtain ⟨p, hp⟩ := VectorBundleOrientationCover.surjective_proj (F := F) (E := E) hι x
  obtain ⟨o, _, _⟩ := existsUnique_vectorBundleOrientation_of_simplyConnected
    (F := F) (E := E) hι x (hp ▸ p.orientation)
  exact ⟨o⟩

end Smoothability

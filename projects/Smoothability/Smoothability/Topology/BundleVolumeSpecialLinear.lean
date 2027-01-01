/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.BundleVolumeFrames
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The actual volume-normalized transitions as special linear matrices -/

public section
noncomputable section

open Bundle Set
open scoped MatrixGroups

namespace Smoothability

/-- Taking the matrix of an actual continuous operator in the fixed product basis is continuous. -/
theorem continuous_complexPairOperatorMatrix : Continuous fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) =>
    LinearMap.toMatrix (Module.Basis.finTwoProd ℂ) (Module.Basis.finTwoProd ℂ) T.toLinearMap := by
  have hc : Continuous fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) =>
      fun i : Fin 2 => T (Module.Basis.finTwoProd ℂ i) :=
    continuous_pi fun _ => continuous_id.clm_apply continuous_const
  convert (Module.Basis.finTwoProd ℂ).continuous_toMatrix.comp hc using 1
  funext T i j
  simp only [Function.comp_apply, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  rfl

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (ℂ × ℂ) E)]
  [FiberBundle (ℂ × ℂ) E] [VectorBundle ℂ (ℂ × ℂ) E]
variable (η : ∀ x, E x [⋀^Fin 2]→L[ℂ] ℂ) (hη0 : ∀ x, η x ≠ 0)

/-- The matrix is the original normalized transition, on its actual overlap. -/
@[expose] def bundleVolumeSpecialLinear
    (e f : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E)) [e.IsLinear ℂ] [f.IsLinear ℂ]
    (x : ↥(e.baseSet ∩ f.baseSet)) : SL(2, ℂ) :=
  ⟨LinearMap.toMatrix (Module.Basis.finTwoProd ℂ) (Module.Basis.finTwoProd ℂ)
    (bundleVolumeTransition η e f x).toLinearMap, by
      rw [LinearMap.det_toMatrix, bundleVolumeTransition_det η hη0 e f x x.property]⟩

omit [VectorBundle ℂ (ℂ × ℂ) E] in
/-- Recovering an operator from this matrix gives exactly the actual original transition. -/
theorem bundleVolumeSpecialLinear_toLin
    (e f : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E)) [e.IsLinear ℂ] [f.IsLinear ℂ]
    (x : ↥(e.baseSet ∩ f.baseSet)) :
    Matrix.toLin (Module.Basis.finTwoProd ℂ) (Module.Basis.finTwoProd ℂ)
      (bundleVolumeSpecialLinear η hη0 e f x : Matrix (Fin 2) (Fin 2) ℂ) =
      (bundleVolumeTransition η e f x).toLinearMap :=
  Matrix.toLin_toMatrix _ _ _

/-- These group-valued transitions are continuous on each original overlap. -/
theorem continuous_bundleVolumeSpecialLinear
    (hη : Continuous fun x => TotalSpace.mk' ((ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ) x (η x))
    (e f : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E))
    [MemTrivializationAtlas e] [MemTrivializationAtlas f] :
    Continuous (bundleVolumeSpecialLinear η hη0 e f) :=
  (continuous_complexPairOperatorMatrix.comp
    (continuousOn_bundleVolumeTransition η hη0 hη e f).domRestrict).subtype_mk _

omit [VectorBundle ℂ (ℂ × ℂ) E] in
/-- The transition from an actual normalized frame to itself is the group identity. -/
theorem bundleVolumeSpecialLinear_self
    (e : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E)) [e.IsLinear ℂ]
    (x : B) (hx : x ∈ e.baseSet) :
    bundleVolumeSpecialLinear η hη0 e e ⟨x, hx, hx⟩ = 1 := by
  have hT : bundleVolumeTransition η e e x = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
    rw [bundleVolumeTransition_eq η hη0 e e x ⟨hx, hx⟩]
    apply ContinuousLinearMap.ext
    intro v
    exact ContinuousLinearEquiv.apply_symm_apply
      (complexVolumeFrame (η x) (hη0 x) (e.continuousLinearEquivAt ℂ x hx)) v
  apply Subtype.ext
  change LinearMap.toMatrix (Module.Basis.finTwoProd ℂ) (Module.Basis.finTwoProd ℂ)
    (bundleVolumeTransition η e e x).toLinearMap = 1
  rw [hT]
  exact LinearMap.toMatrix_id _

omit [VectorBundle ℂ (ℂ × ℂ) E] in
/-- Normalized transitions satisfy multiplication in the original special linear group. -/
theorem bundleVolumeSpecialLinear_mul
    (e f g : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E))
    [e.IsLinear ℂ] [f.IsLinear ℂ] [g.IsLinear ℂ]
    (x : B) (he : x ∈ e.baseSet) (hf : x ∈ f.baseSet) (hg : x ∈ g.baseSet) :
    bundleVolumeSpecialLinear η hη0 f g ⟨x, hf, hg⟩ *
      bundleVolumeSpecialLinear η hη0 e f ⟨x, he, hf⟩ =
      bundleVolumeSpecialLinear η hη0 e g ⟨x, he, hg⟩ := by
  apply Subtype.ext
  let b := Module.Basis.finTwoProd ℂ
  change LinearMap.toMatrix b b (bundleVolumeTransition η f g x).toLinearMap *
    LinearMap.toMatrix b b (bundleVolumeTransition η e f x).toLinearMap =
    LinearMap.toMatrix b b (bundleVolumeTransition η e g x).toLinearMap
  rw [← LinearMap.toMatrix_comp b b b]
  have hL : (bundleVolumeTransition η f g x).toLinearMap.comp
      (bundleVolumeTransition η e f x).toLinearMap =
      (bundleVolumeTransition η e g x).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap
      (bundleVolumeTransition_comp η hη0 e f g x he hf hg)
  exact congrArg (LinearMap.toMatrix b b) hL

end Smoothability

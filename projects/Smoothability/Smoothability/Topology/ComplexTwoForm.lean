/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

The pullback regularity argument follows the licensed Tau Ceti real-form proof in
Geometry/Manifold/DifferentialForm/Pullback/Smooth.lean, specialized here to complex surfaces.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap

/-! # Holomorphic two-forms on the actual tangent bundle of a complex surface -/

public section
noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Smoothability

local notation "I" => 𝓘(ℂ, ℂ × ℂ)
local notation "A" => (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ

/-- A complex two-form is a section of the alternating square of the actual complex cotangent
bundle. No regularity is asserted by this abbreviation alone. -/
abbrev ComplexTwoForm (M : Type*) [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M] :=
  (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℂ] ℂ

variable {M N P : Type*} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
  [TopologicalSpace N] [ChartedSpace (ℂ × ℂ) N]
  [TopologicalSpace P] [ChartedSpace (ℂ × ℂ) P]

/-- Holomorphicity is smoothness over `ℂ` of the actual alternating-bundle section. -/
@[expose] def ComplexTwoForm.IsHolomorphic [IsManifold I 1 M] (η : ComplexTwoForm M) : Prop :=
  ContMDiff I ((I).prod 𝓘(ℂ, A)) ∞ (fun x => TotalSpace.mk' A x (η x))

/-- Pullback along the actual complex manifold derivative. -/
@[expose] def ComplexTwoForm.pullback (f : M → N) (η : ComplexTwoForm N) :
    ComplexTwoForm M := fun x => (η (f x)).compContinuousLinearMap (mfderiv I I f x)

@[simp]
theorem ComplexTwoForm.pullback_apply (f : M → N) (η : ComplexTwoForm N)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    pullback f η x v = η (f x) (mfderiv I I f x ∘ v) := rfl

/-- Pullback at a point depends only on the target form at the image point. -/
theorem ComplexTwoForm.pullback_congr_value {f : M → N} {η θ : ComplexTwoForm N}
    {x : M} (h : η (f x) = θ (f x)) : pullback f η x = pullback f θ x :=
  congrArg (fun a => a.compContinuousLinearMap (mfderiv I I f x)) h

/-- Actual pullbacks compose wherever both maps are differentiable. -/
theorem ComplexTwoForm.pullback_comp_at {x : M} (f : M → N) (g : N → P)
    (hf : MDifferentiableAt I I f x) (hg : MDifferentiableAt I I g (f x))
    (η : ComplexTwoForm P) :
    pullback (g ∘ f) η x = pullback f (pullback g η) x := by
  ext v
  simp only [pullback_apply, mfderiv_comp x hg hf, ContinuousLinearMap.coe_comp,
    Function.comp_assoc]
  rfl

/-- Composition of actual pullback maps for differentiable maps. -/
theorem ComplexTwoForm.pullback_comp (f : M → N) (g : N → P)
    (hf : MDifferentiable I I f) (hg : MDifferentiable I I g) (η : ComplexTwoForm P) :
    pullback (g ∘ f) η = pullback f (pullback g η) := by
  funext x
  exact pullback_comp_at f g (hf x) (hg (f x)) η

/-- Pullback of the zero form is zero. -/
@[simp]
theorem ComplexTwoForm.pullback_zero (f : M → N) : pullback f (0 : ComplexTwoForm N) = 0 := by
  funext x
  ext v
  rfl

/-- Identity pullback on the actual tangent bundle. -/
@[simp]
theorem ComplexTwoForm.pullback_id (η : ComplexTwoForm M) : pullback id η = η := by
  funext x
  ext v
  simp [pullback_apply]

/-- Locally equal point maps induce locally equal pullbacks. -/
theorem ComplexTwoForm.pullback_congr_at {f g : M → N} {x : M}
    (h : f =ᶠ[𝓝 x] g) (η : ComplexTwoForm N) : pullback f η x = pullback g η x := by
  let θ : N → A := fun y => η y
  ext v
  simp only [pullback_apply, h.mfderiv_eq]
  change θ (f x) (mfderiv I I g x ∘ v) = θ (g x) (mfderiv I I g x ∘ v)
  rw [h.eq_of_nhds]

variable [IsManifold I 1 M] [IsManifold I 1 N]

/-- The local-coordinate formula for the actual pullback. -/
theorem ComplexTwoForm.inCoordinates_pullback (η : ComplexTwoForm N) (f : M → N)
    (x y : M) (hy : f y ∈ (trivializationAt (ℂ × ℂ) (TangentSpace I) (f x)).baseSet) :
    ContinuousAlternatingMap.inCoordinates (ℂ × ℂ) ℂ
      (E₁ := TangentSpace I) (E₂ := Trivial M ℂ) x y x y (pullback f η y) =
      (ContinuousAlternatingMap.inCoordinates (ℂ × ℂ) ℂ
        (E₁ := TangentSpace I) (E₂ := Trivial N ℂ) (f x) (f y) (f x) (f y)
        (η (f y))).compContinuousLinearMap
          (inTangentCoordinates I I id f (mfderiv I I f) x y) := by
  have h := ContinuousAlternatingMap.inCoordinates_compContinuousLinearMap
    (F₁ := ℂ × ℂ) (F₂ := ℂ × ℂ) (F₃ := ℂ)
    (V₁ := TangentSpace I) (V₂ := TangentSpace I) (V₃ := Trivial N ℂ)
    (x₀ := x) (y₀ := f x) (z₀ := f x) (z := f y)
    (η (f y)) (mfderiv I I f y) hy
  ext v
  simpa only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M ℂ (trivializationAt ℂ (Trivial M ℂ) x),
    Bundle.Trivial.eq_trivialization N ℂ (trivializationAt ℂ (Trivial N ℂ) (f x)),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_def,
    ContinuousLinearMap.id_apply, inTangentCoordinates, id_eq, pullback_apply]
    using congrArg (fun a => a v) h

/-- Pullback along a holomorphic map preserves holomorphic two-forms, locally. -/
theorem ComplexTwoForm.contMDiffAt_pullback (η : ComplexTwoForm N) {f : M → N} {x : M}
    (hη : ContMDiffAt I ((I).prod 𝓘(ℂ, A)) ∞
      (fun y => TotalSpace.mk' A y (η y)) (f x))
    (hf : ContMDiffAt I I ∞ f x) :
    ContMDiffAt I ((I).prod 𝓘(ℂ, A)) ∞
      (fun y => TotalSpace.mk' A y (pullback f η y)) x := by
  have hcoeff := (contMDiffAt_continuousAlternatingMap_bundle _).mp hη |>.2
  have hc := hcoeff.comp x hf
  have hd := hf.mfderiv_const (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
  have hpre := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℂ) (E := ℂ × ℂ) (F := ℂ × ℂ) (G := ℂ) (ι := Fin 2) ∞
  have hp := (hpre.comp_contMDiffAt hd).clm_apply hc
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffAt_id, hp.congr_of_eventuallyEq ?_⟩
  have hmem : f ⁻¹' (trivializationAt (ℂ × ℂ) (TangentSpace I) (f x)).baseSet ∈ 𝓝 x :=
    hf.continuousAt.preimage_mem_nhds
      ((trivializationAt (ℂ × ℂ) (TangentSpace I) (f x)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (f x)))
  filter_upwards [hmem] with y hy
  simpa only [Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
    using inCoordinates_pullback η f x y hy

/-- Holomorphic pullback is a theorem about the ordinary alternating-bundle section. -/
theorem ComplexTwoForm.IsHolomorphic.pullback (η : ComplexTwoForm N)
    (hη : η.IsHolomorphic) {f : M → N} (hf : ContMDiff I I ∞ f) :
    (η.pullback f).IsHolomorphic :=
  fun x => ComplexTwoForm.contMDiffAt_pullback η (hη (f x)) (hf x)

/-- Holomorphicity is detected near any point in the image of a local biholomorphism. -/
theorem ComplexTwoForm.contMDiffAt_of_pullback (η : ComplexTwoForm N)
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (hη : (pullback f η).IsHolomorphic) (x : M) :
    ContMDiffAt I ((I).prod 𝓘(ℂ, A)) ∞
      (fun y => TotalSpace.mk' A y (η y)) (f x) := by
  let g := (hf x).localInverse
  have hg : ContMDiffAt I I ∞ g (f x) :=
    (hf x).contMDiffOn_localInverse.contMDiffAt
      ((hf x).localInverse_open_source.mem_nhds (hf x).localInverse_mem_source)
  have hr := contMDiffAt_pullback (pullback f η) (hη (g (f x))) hg
  apply hr.congr_of_eventuallyEq
  have hU := (hf x).localInverse_open_source.mem_nhds (hf x).localInverse_mem_source
  filter_upwards [hU] with z hz
  have hgz : ContMDiffAt I I ∞ g z :=
    (hf x).contMDiffOn_localInverse.contMDiffAt ((hf x).localInverse_open_source.mem_nhds hz)
  have he : f ∘ g =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem ((hf x).localInverse_open_source.mem_nhds hz)
      (hf x).localInverse_eqOn_right
  have h := pullback_comp_at g f (hgz.mdifferentiableAt (by simp))
    ((hf (g z)).mdifferentiableAt (by simp)) η
  rw [pullback_congr_at he η, pullback_id] at h
  exact congrArg (fun a => TotalSpace.mk' A z a) h

/-- Holomorphicity is detected after pullback by a surjective local biholomorphism. -/
theorem ComplexTwoForm.isHolomorphic_of_pullback (η : ComplexTwoForm N)
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f) (hs : Function.Surjective f)
    (hη : (pullback f η).IsHolomorphic) : η.IsHolomorphic := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact contMDiffAt_of_pullback η f hf hη x

/-- The constant complex alternating form, with its canonical identification on model tangents. -/
@[expose] def ComplexTwoForm.const (a : A) : ComplexTwoForm (ℂ × ℂ) :=
  fun x => a.compContinuousLinearMap (NormedSpace.fromTangentSpace x).toContinuousLinearMap

/-- Constant coordinate forms are holomorphic as sections of the actual cotangent bundle. -/
theorem ComplexTwoForm.const_isHolomorphic (a : A) : (const a).IsHolomorphic := by
  intro x
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have hcoord : (fun y : ℂ × ℂ =>
      ContinuousAlternatingMap.inCoordinates (ℂ × ℂ) ℂ
        (E₁ := TangentSpace I) (E₂ := Trivial (ℂ × ℂ) ℂ) x y x y (const a y)) =
      fun _ => a := by
    funext y
    ext v
    simp only [const, ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.eq_trivialization (ℂ × ℂ) ℂ
        (trivializationAt ℂ (Trivial (ℂ × ℂ) ℂ) x),
      Bundle.Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space]
    rfl
  rw [hcoord]
  exact contMDiffAt_const

omit [IsManifold I 1 M] [IsManifold I 1 N] in
/-- Local biholomorphisms detect equality of forms at every point of their source. -/
theorem ComplexTwoForm.pullback_injective_at (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f) (x : M) {η θ : ComplexTwoForm N}
    (h : pullback f η x = pullback f θ x) : η (f x) = θ (f x) := by
  let e := (hf x).mfderivToContinuousLinearEquiv (by simp)
  ext v
  have he := congrArg (fun a => a (fun i => e.symm (v i))) h
  change η (f x) (fun i => e (e.symm (v i))) =
    θ (f x) (fun i => e (e.symm (v i))) at he
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using he

/-- In the model space, pullback of a constant form is evaluation on the ordinary derivative. -/
theorem ComplexTwoForm.pullback_const_apply (a : A) (f : (ℂ × ℂ) → ℂ × ℂ)
    (x : ℂ × ℂ) (v : Fin 2 → TangentSpace I x) :
    pullback f (const a) x v =
      a (fun i => fderiv ℂ f x (NormedSpace.fromTangentSpace x (v i))) := by
  simp only [pullback_apply, const, mfderiv_eq_fderiv,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

/-- The constant form vanishes at a model point exactly when its alternating map vanishes. -/
theorem ComplexTwoForm.const_ne_zero (a : A) (ha : a ≠ 0) (x : ℂ × ℂ) : const a x ≠ 0 := by
  intro h
  apply ha
  ext v
  exact congrArg (fun b => b (fun i => (NormedSpace.fromTangentSpace x).symm (v i))) h

omit [IsManifold I 1 M] [IsManifold I 1 N] in
/-- An invertible actual derivative preserves nonvanishing under pullback. -/
theorem ComplexTwoForm.pullback_ne_zero (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (η : ComplexTwoForm N) (x : M) (hη : η (f x) ≠ 0) : pullback f η x ≠ 0 := by
  intro h
  apply hη
  apply pullback_injective_at f hf x (η := η) (θ := (0 : ComplexTwoForm N))
  simpa only [pullback_zero, Pi.zero_apply] using h

end Smoothability

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth scalar descent along a surjective local diffeomorphism

A smooth function constant on the fibers descends to an actual smooth function
on the base. Smoothness follows from the existing smooth local inverses.
Pullback and descent form a linear equivalence without compactness, covering,
or regularity hypotheses.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace SmoothMapTopology

variable {E N E' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace M] [ChartedSpace E' M]

/-- The natural submodule of smooth functions constant on every fiber. -/
def fiberConstant (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯) :
    Submodule ℝ C^∞⟮𝓘(ℝ, E), N; ℝ⟯ where
  carrier := {F | ∀ x y, π x = π y → F x = F y}
  zero_mem' := fun _ _ _ => rfl
  add_mem' hF hG x y hxy := congrArg₂ (· + ·) (hF x y hxy) (hG x y hxy)
  smul_mem' a _ hF x y hxy := congrArg (fun z : ℝ => a * z) (hF x y hxy)

/-- Pullback takes values in the actual fiber-constant submodule. -/
def fiberPullback (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯) :
    C^∞⟮𝓘(ℝ, E'), M; ℝ⟯ →ₗ[ℝ] fiberConstant π where
  toFun f := ⟨f.comp π, fun _ _ h => congrArg f h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Fiber-valued pullback is ordinary composition at every point. -/
@[simp]
theorem fiberPullback_apply (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (f : C^∞⟮𝓘(ℝ, E'), M; ℝ⟯) (x : N) : (fiberPullback π f).val x = f (π x) := rfl

/-- Descent evaluates at any lift. Fiber constancy makes this independent of the
chosen lift, and the local smooth inverses prove that the descended function is smooth. -/
def desc (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) :
    fiberConstant π →ₗ[ℝ] C^∞⟮𝓘(ℝ, E'), M; ℝ⟯ where
  toFun F := ⟨fun y => F.val (hsurj y).choose, by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    refine (F.val.contMDiff.contMDiffAt.comp _
      (hπ x).contMDiffAt_localInverse).congr_of_eventuallyEq ?_
    filter_upwards [(hπ x).localInverse_open_source.mem_nhds
      (hπ x).localInverse_mem_source] with z hz
    exact F.property _ _ ((hsurj z).choose_spec.trans
      ((hπ x).localInverse_right_inv hz).symm)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of the descended function at the image of any lift is the original value. -/
@[simp]
theorem desc_apply (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) (F : fiberConstant π) (x : N) :
    desc π hπ hsurj F (π x) = F.val x :=
  F.property _ _ (hsurj (π x)).choose_spec

/-- Pulling back the actual descended smooth function gives the original function. -/
@[simp]
theorem desc_comp (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) (F : fiberConstant π) :
    (desc π hπ hsurj F).comp π = F.val := by
  ext x
  exact desc_apply π hπ hsurj F x

/-- Descending the pullback gives the original smooth function on the base. -/
@[simp]
theorem desc_fiberPullback (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) (f : C^∞⟮𝓘(ℝ, E'), M; ℝ⟯) :
    desc π hπ hsurj (fiberPullback π f) = f := by
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  exact desc_apply π hπ hsurj (fiberPullback π f) x

/-- Pullback is a linear equivalence onto the fiber-constant smooth functions;
its inverse is the actual smooth descent map. -/
def pullbackLinearEquiv (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) :
    C^∞⟮𝓘(ℝ, E'), M; ℝ⟯ ≃ₗ[ℝ] fiberConstant π where
  __ := fiberPullback π
  invFun := desc π hπ hsurj
  left_inv := desc_fiberPullback π hπ hsurj
  right_inv F := Subtype.ext (desc_comp π hπ hsurj F)

end SmoothMapTopology

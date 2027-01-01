/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechContinuousCohomology
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Continuous defects of lifts of Čech transition functions

The kernel coordinate is taken through the actual embedding of a group extension. Consequently
the defect is a continuous coefficient function on each original triple intersection.
-/

public section
noncomputable section
open CategoryTheory Topology

namespace Smoothability
variable {X ι A E G : Type*} [TopologicalSpace X]
  [AddCommGroup A] [TopologicalSpace A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G]
  (U : ι → Set X)

/-- The transition equation on all actual triple intersections, with maps taking source
coordinates to target coordinates. Repeated indices are allowed. -/
@[expose] def IsCechOneCocycle (g : CechContinuousCochain U G 1) : Prop :=
  ∀ (a : Fin 3 → ι) (x : cechOverlap U a),
    cechContinuousPullback U (0 : Fin 3).succAbove g a x *
      cechContinuousPullback U (2 : Fin 3).succAbove g a x =
        cechContinuousPullback U (1 : Fin 3).succAbove g a x

variable (S : GroupExtension (Multiplicative A) E G) (hS : IsEmbedding S.inl)

/-- A continuous map into the actual kernel has a continuous coordinate in the given extension. -/
@[expose] def extensionKernelCoordinate {Y : Type*} [TopologicalSpace Y]
    (f : C(Y, E)) (hf : ∀ y, S.rightHom (f y) = 1) : C(Y, A) := by
  have hr (y : Y) : f y ∈ Set.range S.inl := by
    change f y ∈ S.inl.range
    rw [S.range_inl_eq_ker_rightHom]
    exact hf y
  exact ⟨fun y => (hS.toHomeomorph.symm ⟨f y, hr y⟩).toAdd,
    continuous_toAdd.comp
      (hS.toHomeomorph.symm.continuous.comp (f.continuous.subtype_mk hr))⟩

omit [IsTopologicalGroup E] [TopologicalSpace G] in
/-- Re-including the kernel coordinate gives the original group element, with no chosen section. -/
theorem extensionKernelCoordinate_inl {Y : Type*} [TopologicalSpace Y]
    (f : C(Y, E)) (hf : ∀ y, S.rightHom (f y) = 1) (y : Y) :
    S.inl (Multiplicative.ofAdd (extensionKernelCoordinate S hS f hf y)) = f y := by
  have hr : f y ∈ Set.range S.inl := by
    change f y ∈ S.inl.range
    rw [S.range_inl_eq_ker_rightHom]
    exact hf y
  have he := congrArg Subtype.val (hS.toHomeomorph.apply_symm_apply ⟨f y, hr⟩)
  simpa only [Topology.IsEmbedding.toHomeomorph_apply_coe, extensionKernelCoordinate,
    ContinuousMap.coe_mk, ofAdd_toAdd] using he

variable (g : CechContinuousCochain U G 1) (hg : IsCechOneCocycle U g)
  (l : CechContinuousCochain U E 1)
  (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap U a), S.rightHom (l a x) = g a x)

/-- The original triple-overlap defect of continuous lifts, expressed in the actual kernel. -/
@[expose] def cechLiftDefect : CechContinuousCochain U A 2 :=
  fun a => extensionKernelCoordinate S hS
    ((cechContinuousPullback U (0 : Fin 3).succAbove l a *
      cechContinuousPullback U (2 : Fin 3).succAbove l a) *
        (cechContinuousPullback U (1 : Fin 3).succAbove l a)⁻¹) (by
      intro x
      simp only [ContinuousMap.mul_apply, ContinuousMap.inv_apply, map_mul, map_inv]
      change S.rightHom (l _ _) * S.rightHom (l _ _) * (S.rightHom (l _ _))⁻¹ = 1
      rw [hl, hl, hl]
      exact mul_inv_eq_one.mpr (hg a x))

/-- The kernel defect measures the exact failure of the lifted transitions to compose. -/
theorem cechLiftDefect_inl (a : Fin 3 → ι) (x : cechOverlap U a) :
    S.inl (Multiplicative.ofAdd (cechLiftDefect U S hS g hg l hl a x)) =
      cechContinuousPullback U (0 : Fin 3).succAbove l a x *
        cechContinuousPullback U (2 : Fin 3).succAbove l a x *
          (cechContinuousPullback U (1 : Fin 3).succAbove l a x)⁻¹ :=
  extensionKernelCoordinate_inl S hS _ _ x

/-- Multiplying the direct lifted transition by the defect recovers the two-step transition. -/
theorem cechLiftDefect_mul (a : Fin 3 → ι) (x : cechOverlap U a) :
    S.inl (Multiplicative.ofAdd (cechLiftDefect U S hS g hg l hl a x)) *
      cechContinuousPullback U (1 : Fin 3).succAbove l a x =
        cechContinuousPullback U (0 : Fin 3).succAbove l a x *
          cechContinuousPullback U (2 : Fin 3).succAbove l a x := by
  rw [cechLiftDefect_inl, inv_mul_cancel_right]

/-- The defect vanishes exactly when these same continuous lifts satisfy the cocycle equation. -/
theorem cechLiftDefect_eq_zero_iff :
    cechLiftDefect U S hS g hg l hl = 0 ↔ IsCechOneCocycle U l := by
  constructor
  · intro h a x
    have hm := cechLiftDefect_mul U S hS g hg l hl a x
    rw [h] at hm
    simpa only [Pi.zero_apply, ContinuousMap.zero_apply, ofAdd_zero,
      map_one, one_mul] using hm.symm
  · intro h
    funext a
    apply ContinuousMap.ext
    intro x
    apply Multiplicative.ofAdd.injective
    apply S.inl_injective
    rw [cechLiftDefect_inl, h a x, mul_inv_cancel]
    exact (map_one S.inl).symm

/-- Equal lift families have equal defects, independently of the supplied projection proofs. -/
theorem cechLiftDefect_congr (l' : CechContinuousCochain U E 1)
    (hl' : ∀ (a : Fin 2 → ι) (x : cechOverlap U a), S.rightHom (l' a x) = g a x)
    (h : l = l') :
    cechLiftDefect U S hS g hg l hl = cechLiftDefect U S hS g hg l' hl' := by
  cases h
  rfl

end Smoothability

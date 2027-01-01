/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexTwoFormDescent

/-! # Gluing holomorphic two-forms in an actual family of local parametrizations -/

public section
noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace Smoothability.ComplexTwoForm

local notation "I" => 𝓘(ℂ, ℂ × ℂ)
local notation "A" => (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ

variable {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (ℂ × ℂ) (M i)]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℂ × ℂ) N]
  (f : ∀ i, M i → N) (hf : ∀ i, IsLocalDiffeomorph I I ∞ (f i))
  (hs : ∀ y, ∃ i x, f i x = y) (η : ∀ i, ComplexTwoForm (M i))

/-- Equality on the actual target tangent fibres of every overlap. -/
@[expose] def FamilyCompatible : Prop :=
  ∀ i j x y (h : f i x = f j y), h ▸ pushAt (f i) (hf i) (η i) x =
    pushAt (f j) (hf j) (η j) y

/-- The glued section chooses a chart over the point and uses its actual inverse derivative. -/
@[expose] def glue : ComplexTwoForm N := fun y =>
  let i := Classical.choose (hs y)
  let x := Classical.choose (Classical.choose_spec (hs y))
  (Classical.choose_spec (Classical.choose_spec (hs y))) ▸ pushAt (f i) (hf i) (η i) x

/-- Compatibility removes the choice of parametrization from the value of the glued section. -/
theorem glue_apply (hc : FamilyCompatible f hf η) (i : ι) (x : M i) :
    glue f hf hs η (f i x) = pushAt (f i) (hf i) (η i) x :=
  hc (Classical.choose (hs (f i x))) i
    (Classical.choose (Classical.choose_spec (hs (f i x)))) x
      (Classical.choose_spec (Classical.choose_spec (hs (f i x))))

/-- The original local forms are precisely the pullbacks of the glued form. -/
theorem pullback_glue (hc : FamilyCompatible f hf η) (i : ι) :
    pullback (f i) (glue f hf hs η) = η i := by
  funext x
  ext v
  rw [pullback_apply, glue_apply f hf hs η hc]
  let e := (hf i x).mfderivToContinuousLinearEquiv (by simp)
  change η i x (fun j => e.symm (e (v j))) = η i x v
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- The glued section is holomorphic in the original target manifold structure. -/
theorem isHolomorphic_glue [∀ i, IsManifold I 1 (M i)] [IsManifold I 1 N]
    (hc : FamilyCompatible f hf η) (hη : ∀ i, (η i).IsHolomorphic) :
    (glue f hf hs η).IsHolomorphic := by
  intro y
  obtain ⟨i, x, rfl⟩ := hs y
  apply contMDiffAt_of_pullback _ (f i) (hf i) _ x
  rw [pullback_glue f hf hs η hc]
  exact hη i

/-- Nonvanishing on the local parametrizations proves nonvanishing of the actual section. -/
theorem glue_ne_zero (hc : FamilyCompatible f hf η) (hη : ∀ i x, η i x ≠ 0) (y : N) :
    glue f hf hs η y ≠ 0 := by
  obtain ⟨i, x, rfl⟩ := hs y
  intro hzero
  apply hη i x
  have h := congrFun (pullback_glue f hf hs η hc i) x
  rw [pullback, hzero] at h
  exact h.symm.trans (by ext v; rfl)

end Smoothability.ComplexTwoForm

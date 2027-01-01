/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Translation invariance of the manifold derivative, including singular points. -/
noncomputable section
open Manifold
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Subtracting a constant leaves the manifold derivative unchanged, even
where the function is not differentiable. -/
theorem mfderiv_sub_const (f : M → F) (c : F) (x : M) :
    mfderiv I 𝓘(𝕜, F) (fun y => f y - c) x = mfderiv I 𝓘(𝕜, F) f x := by
  classical
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F) f x
  · have hh := mfderiv_sub hf (mdifferentiableAt_const (c := c))
    have hz : (mfderiv I 𝓘(𝕜, F) (fun _ : M => c) x :
        TangentSpace I x →L[𝕜] F) = 0 := mfderiv_const
    rw [hz] at hh
    exact hh.trans (sub_zero (mfderiv I 𝓘(𝕜, F) f x : TangentSpace I x →L[𝕜] F))
  · have hs : ¬ MDifferentiableAt I 𝓘(𝕜, F) (fun y => f y - c) x := by
      intro h
      have hh := h.add (mdifferentiableAt_const (c := c))
      have he : (fun y => f y - c) + (fun _ => c) = f := by
        funext y
        simp only [Pi.add_apply, sub_add_cancel]
      rw [he] at hh
      exact hf hh
    rw [mfderiv_zero_of_not_mdifferentiableAt hs,
      mfderiv_zero_of_not_mdifferentiableAt hf]
    rfl

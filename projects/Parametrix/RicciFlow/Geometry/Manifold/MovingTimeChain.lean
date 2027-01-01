/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # The actual manifold velocity chain rule with a moving vector input -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The actual velocity of a moving input separates into fixed-input time
velocity and the spatial differential applied to the input velocity. -/
theorem MDifferentiableAt.mfderiv_comp_time_curve
    {f : ℝ × F → M} {u : ℝ → F} {t : ℝ} {v : F}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) I f (t, u t))
    (hu : HasDerivAt u v t) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => f (s, u s)) t
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
      mfderiv 𝓘(ℝ, ℝ) I (fun s => f (s, u t)) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) +
        mfderiv 𝓘(ℝ, F) I (fun w => f (t, w)) (u t)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (u t)).symm v) := by
  have hud : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) u t := hu.differentiableAt.mdifferentiableAt
  have harg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      (fun s => (s, u s)) t := mdifferentiableAt_id.prodMk hud
  have hc := mfderiv_comp_apply t hf harg ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)
  have hvel : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      (fun s => (s, u s)) t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (u t)).symm v) := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      (fun s => (id s, u s)) t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = _
    rw [mfderiv_prodMk mdifferentiableAt_id hud]
    simp only [mfderiv_id, mfderiv_eq_fderiv, hu.hasFDerivAt.fderiv]
    change ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (u t)).symm
        (((NormedSpace.fromTangentSpace (𝕜 := ℝ) t)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) • v)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, one_smul]
  rw [hvel] at hc
  exact hc.trans (mfderiv_prod_eq_add_apply hf)

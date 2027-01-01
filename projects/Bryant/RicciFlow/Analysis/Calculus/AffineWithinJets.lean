/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Actual full within-jets under affine restrictions -/
noncomputable section
open Set
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Full jets of an affine restriction are restrictions of the actual original
full jets. The source derivative set may be any unique-differentiability subset
mapping into the original set; neither set needs to be open. -/
theorem iteratedFDerivWithin_comp_affine
    {S : Set E} {T : Set G} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f S) (A : G →ᴬ[ℝ] E)
    (hmap : MapsTo A T S) {x : G} (hx : x ∈ T) (k : ℕ) :
    iteratedFDerivWithin ℝ k (f ∘ A) T x =
      (iteratedFDerivWithin ℝ k f S (A x)).compContinuousLinearMap
        (fun _ => A.contLinear) := by
  exact (((hf.ftaylorSeriesWithin hS).comp_continuousAffineMap A).mono hmap
    |>.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hT hx).symm

/-- The affine jet identity only requires smoothness within the target set at
its actual image point. Localizing both sets preserves their boundary faces. -/
theorem iteratedFDerivWithin_comp_affine_at
    {S : Set E} {T : Set G} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : E → F} (A : G →ᴬ[ℝ] E) (hmap : MapsTo A T S) {x : G} (hx : x ∈ T)
    (hf : ContDiffWithinAt ℝ ∞ f S (A x)) (k : ℕ) :
    iteratedFDerivWithin ℝ k (f ∘ A) T x =
      (iteratedFDerivWithin ℝ k f S (A x)).compContinuousLinearMap
        (fun _ => A.contLinear) := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf.contDiffOn' (m := (k : WithTop ℕ∞)) (by simp) (by simp)
  rw [insert_eq_of_mem (hmap hx)] at hfU
  have hAU : IsOpen (A ⁻¹' U) := hU.preimage A.continuous
  rw [← iteratedFDerivWithin_inter_open hAU hxU,
    ← iteratedFDerivWithin_inter_open (f := f) hU hxU]
  exact (((hfU.ftaylorSeriesWithin (hS.inter hU)).comp_continuousAffineMap A).mono
    (show MapsTo A (T ∩ A ⁻¹' U) (S ∩ U) from fun y hy => ⟨hmap hy.1, hy.2⟩)
    |>.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl (hT.inter hAU) ⟨hx, hxU⟩).symm

end RicciFlow.Analysis.Calculus

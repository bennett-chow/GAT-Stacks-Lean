/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Basic

/-! # Recovering the same mixed seed from a finite chart partition -/
noncomputable section
open Set Function
namespace RicciFlow.VolumeDichotomy

/-- Multiplying the summed seed by one common coordinate observable commutes
with finite chart assembly, including all points outside the atlas image.
The coordinate bridge prevents independent chart signs or coordinate choices. -/
theorem closedChart_finite_mixed_seed_recovery
    {J M Z : Type*} [Fintype J] {X : J → Type*}
    (e : M → Z) (ie : Injective e) (a : ∀ j, X j → Z) (ia : ∀ j, Injective (a j))
    (f b : M → ℝ) (g u : ∀ j, X j → ℝ) (χ : ℝ → ℝ)
    (recover : ∀ z, (∑ j, (a j).extend (g j) 0 z) = e.extend f 0 z)
    (coordinate : ∀ j x, u j x = e.extend b 0 (a j x)) :
    ∀ z, (∑ j, (a j).extend (fun x => g j x * χ (u j x)) 0 z) =
      e.extend (fun x => f x * χ (b x)) 0 z := by
  classical
  intro z
  have piece j : (a j).extend (fun x => g j x * χ (u j x)) 0 z =
      (a j).extend (g j) 0 z * χ (e.extend b 0 z) := by
    by_cases hit : z ∈ range (a j)
    · obtain ⟨x,rfl⟩ := hit
      rw [(ia j).extend_apply,(ia j).extend_apply,coordinate]
    · simp only [extend_apply' _ (0 : Z → ℝ) _ hit,Pi.zero_apply,zero_mul]
  rw [Finset.sum_congr rfl (fun j _ => piece j),← Finset.sum_mul,recover]
  by_cases hit : z ∈ range e
  · obtain ⟨x,rfl⟩ := hit
    rw [ie.extend_apply,ie.extend_apply,ie.extend_apply]
  · simp only [extend_apply' _ (0 : Z → ℝ) _ hit,Pi.zero_apply,zero_mul]

end RicciFlow.VolumeDichotomy

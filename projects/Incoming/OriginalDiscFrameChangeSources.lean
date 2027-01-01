/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFrameChange
import OriginalDiscLogLevelsSources

/-! # Normalization by the sum of projection weights -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- If one of the projections is regular, the denominator
in the normalized family is positive in either chart. -/
def nativeDiscProjectionShareContract : Prop :=
  ∀ {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (s t : ι → E → ℂ) (b c : ι → E → E) (a : E → ℂ) (ψ : E → E) (x : E),
    DifferentiableAt ℂ a x → DifferentiableAt ℂ ψ x →
    a x ≠ 0 → (fderiv ℂ ψ x).det ≠ 0 →
    (∀ j, DifferentiableAt ℂ (t j) (ψ x)) → (∀ j, DifferentiableAt ℂ (c j) (ψ x)) →
    (∀ j, s j =ᶠ[𝓝 x] a • (t j ∘ ψ)) → (∀ j, b j =ᶠ[𝓝 x] a • (c j ∘ ψ)) →
    (∃ j, 0 < nativeDiscProjectionMass (t j) (c j) (ψ x)) →
    let F := fun j => nativeDiscProjectionMass (s j) (b j) x
    let G := fun j => nativeDiscProjectionMass (t j) (c j) (ψ x)
    0 < ∑ j, F j ∧ 0 < ∑ j, G j ∧
      ∀ j, F j / (∑ k, F k) = G j / (∑ k, G k) ∧
        F j / (∑ k, F k) ∈ Icc (0 : ℝ) 1 ∧ (0 < F j / (∑ k, F k) ↔ 0 < F j)

/-- Every squared product changes by the same positive factor,
so each quotient agrees on the entire overlap. -/
theorem native_disc_projection_share : nativeDiscProjectionShareContract := by
  intro E ι _ _ _ _ s t b c a ψ x ha hp hn hd ht hc hs hb ho F G
  let A := ‖a x ^ (2 * Module.finrank ℂ E + 1) * (fderiv ℂ ψ x).det‖ ^ 2
  have hA : 0 < A := pow_pos (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hn) hd)) 2
  have he (j) : F j = A * G j :=
    (native_disc_frame_change (s j) (t j) a (b j) (c j) ψ x ha hp (ht j) (hc j)
      (hs j) (hb j)).2
  have hG (j) : 0 ≤ G j := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hF (j) : 0 ≤ F j := (he j).symm ▸ mul_nonneg hA.le (hG j)
  obtain ⟨i, hi⟩ := ho
  have hg : 0 < ∑ j, G j :=
    Finset.sum_pos' (fun j _ => hG j) ⟨i, Finset.mem_univ _, hi⟩
  have hs' : ∑ j, F j = A * ∑ j, G j := by simp only [he, Finset.mul_sum]
  have hf : 0 < ∑ j, F j := hs'.symm ▸ mul_pos hA hg
  refine ⟨hf, hg, ?_⟩
  intro j
  refine ⟨?_, ⟨div_nonneg (hF j) hf.le, (div_le_one hf).mpr ?_⟩, ?_⟩
  · rw [hs', he j, mul_div_mul_left _ _ hA.ne']
  · exact Finset.single_le_sum (fun i _ => hF i) (Finset.mem_univ j)
  · rw [lt_div_iff₀ hf, zero_mul]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_projection_share))

end DifferentialGeometry.PDE.RicciFlow
end

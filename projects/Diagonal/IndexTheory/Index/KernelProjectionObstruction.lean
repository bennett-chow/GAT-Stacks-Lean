import IndexTheory.Index.CompactErrorEstimate
import Mathlib.Tactic.Linter
noncomputable section
namespace IndexTheory.Index.KernelProjectionObstruction
/-- Once the complementary coefficient is uniformly bounded on a solution
fiber, the entire coefficient is uniformly bounded exactly when its actual
kernel projection is uniformly bounded. The kernel is not assumed to vanish. -/
theorem uniform_norm_iff_kernel_projection {X F R E Z W : Type*}
    [Zero F] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : E →L[ℝ] (Z × W)) (G : X → F) (f : X → R) (j : X → E)
    (h : ∀ η, ∃ A : ℝ, 0 ≤ A ∧ ∀ x, G x = 0 → f x = η →
      ‖j x - D.ker.starProjection (j x)‖ ≤ A) :
    ∀ η,
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x, G x = 0 → f x = η → ‖j x‖ ≤ B) ↔
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x, G x = 0 → f x = η →
        ‖D.ker.starProjection (j x)‖ ≤ B) := by
  intro η
  constructor
  · rintro ⟨B,hB,hx⟩
    exact ⟨B,hB,fun x hG hf => (D.ker.norm_starProjection_apply_le (j x)).trans (hx x hG hf)⟩
  · rintro ⟨B,hB,hx⟩
    obtain ⟨A,hA,hr⟩ := h η
    refine ⟨A+B,add_nonneg hA hB,fun x hG hf => ?_⟩
    calc
      ‖j x‖ = ‖j x - D.ker.starProjection (j x) + D.ker.starProjection (j x)‖ := by
        simp only [sub_add_cancel]
      _ ≤ ‖j x - D.ker.starProjection (j x)‖ + ‖D.ker.starProjection (j x)‖ := norm_add_le _ _
      _ ≤ A+B := add_le_add (hr x hG hf) (hx x hG hf)
end IndexTheory.Index.KernelProjectionObstruction
#lint- only unusedArguments simpNF synTaut

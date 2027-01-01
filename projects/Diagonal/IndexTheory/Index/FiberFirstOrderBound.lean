import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter
noncomputable section
namespace IndexTheory.Index.FiberFirstOrderBound
/-- A proved first-order lower estimate and a genuinely uniform simultaneous
fiber output bound imply an affine coefficient estimate on the same fiber.
The coefficient L2 remainder is retained explicitly. -/
theorem affine_on_fiber {X P F R Y W V : Type*}
    [Zero F] [NormedAddCommGroup Y] [NormedAddCommGroup W] [NormedAddCommGroup V]
    (G : X → F) (f : X → R) (π : X → P)
    (r : P → Y) (d : P → W) (i : P → V) (q c : X → W)
    (hfirst : ∃ K : ℝ, 0<K ∧ ∀ p, ‖r p‖≤K*(‖d p‖+‖i p‖))
    (houtput : ∀ η, ∃ B : ℝ, 0≤B ∧ ∀ x, G x=0 → f x=η →
      ‖q x‖≤B ∧ ‖c x‖≤B ∧ ‖d (π x)‖≤B) :
    ∀ η, ∃ A : ℝ, 0<A ∧ ∀ x, G x=0 → f x=η →
      ‖r (π x)‖≤A*(1+‖i (π x)‖) := by
  obtain ⟨K,hK,hfirst⟩ := hfirst
  intro η
  obtain ⟨B,hB,houtput⟩ := houtput η
  refine ⟨K*(B+1),mul_pos hK (by linarith),?_⟩
  intro x hx hη
  have hd := (houtput x hx hη).2.2
  have h := (hfirst (π x)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) hK.le)
  have hn := norm_nonneg (i (π x))
  nlinarith [mul_nonneg hB hn,mul_nonneg hK.le (mul_nonneg hB hn)]
end IndexTheory.Index.FiberFirstOrderBound
#lint- only unusedArguments simpNF synTaut

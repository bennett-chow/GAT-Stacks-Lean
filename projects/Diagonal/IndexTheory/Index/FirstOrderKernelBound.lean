import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linter
import Mathlib.Tactic.Linarith
noncomputable section
namespace IndexTheory.Index.FirstOrderKernelBound
/-- Restrict a proved first-order estimate to the actual kernel without
requiring approximation within that kernel. -/
theorem restrict_to_zero {P X Y Z W V : Type*}
    [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedAddCommGroup W] [NormedAddCommGroup V]
    (r : X → Y) (δ : X → Z) (d : X → W) (i : X → V)
    (h : ∃ K : ℝ, 0<K ∧ ∀ x, ‖r x‖≤K*(‖δ x‖+‖d x‖+‖i x‖))
    (J : P → X) (hδ : ∀ p, δ (J p)=0) :
    ∃ K : ℝ, 0<K ∧ ∀ p, ‖r (J p)‖≤K*(‖d (J p)‖+‖i (J p)‖) := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun p => by simpa only [hδ p,norm_zero,zero_add] using h (J p)⟩

/-- A genuinely uniform bound for the first-order output gives an affine H1
bound with the lower-order coefficient norm still explicitly retained. -/
theorem affine_bound_of_output_bound {P Y W V : Type*}
    [NormedAddCommGroup Y] [NormedAddCommGroup W] [NormedAddCommGroup V]
    (r : P → Y) (d : P → W) (i : P → V)
    (h : ∃ K : ℝ, 0<K ∧ ∀ p, ‖r p‖≤K*(‖d p‖+‖i p‖))
    (S : Set P) {B : ℝ} (hB : 0≤B) (hd : ∀ p ∈ S, ‖d p‖≤B) :
    ∃ A : ℝ, 0<A ∧ ∀ p ∈ S, ‖r p‖≤A*(1+‖i p‖) := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K*(B+1),mul_pos hK (by linarith),?_⟩
  intro p hp
  have hh := (h p).trans (mul_le_mul_of_nonneg_left (add_le_add (hd p hp) le_rfl) hK.le)
  have hn := norm_nonneg (i p)
  nlinarith [mul_nonneg hB hn,mul_nonneg hK.le (mul_nonneg hB hn)]
end IndexTheory.Index.FirstOrderKernelBound
#lint- only unusedArguments simpNF synTaut

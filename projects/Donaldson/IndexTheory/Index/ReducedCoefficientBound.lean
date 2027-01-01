import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linter
noncomputable section
namespace IndexTheory.Index.ReducedCoefficientBound
/-- Restrict a proved kernel-reduced bound through an actual inclusion when
the genuine first-order norm agrees with the named physical output. -/
theorem restrict_by_output_norm {P E F W : Type*} [Norm E] [Norm F] [Norm W]
    (J : P → E) (r : E → E) (T : E → F) (d : P → W)
    (h : ∃ K : ℝ, 0≤K ∧ ∀ x, ‖r x‖≤K*‖T x‖)
    (heq : ∀ p, ‖T (J p)‖=‖d p‖) :
    ∃ K : ℝ, 0≤K ∧ ∀ p, ‖r (J p)‖≤K*‖d p‖ := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun p => by simpa only [heq p] using h (J p)⟩

/-- A genuinely uniform physical output estimate gives a uniform estimate
for the proved kernel-reduced coefficient on the same literal fiber. -/
theorem uniform_on_fiber {X P F R Y W : Type*} [Zero F] [Norm Y] [Norm W]
    (G : X → F) (f : X → R) (π : X → P) (r : P → Y) (d : P → W) (q c : X → W)
    (h : ∃ K : ℝ, 0≤K ∧ ∀ p, ‖r p‖≤K*‖d p‖)
    (ho : ∀ η, ∃ B : ℝ, 0≤B ∧ ∀ x, G x=0 → f x=η →
      ‖q x‖≤B ∧ ‖c x‖≤B ∧ ‖d (π x)‖≤B) :
    ∀ η, ∃ A : ℝ, 0≤A ∧ ∀ x, G x=0 → f x=η → ‖r (π x)‖≤A := by
  obtain ⟨K,hK,h⟩ := h
  intro η
  obtain ⟨B,hB,ho⟩ := ho η
  exact ⟨K*B,mul_nonneg hK hB,fun x hx hη =>
    (h (π x)).trans (mul_le_mul_of_nonneg_left (ho x hx hη).2.2 hK)⟩
end IndexTheory.Index.ReducedCoefficientBound
#lint- only unusedArguments simpNF synTaut

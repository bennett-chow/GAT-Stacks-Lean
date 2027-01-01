import IndexTheory.Index.ResidualBoundDenseExtension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ResidualBoundCompletion

/-- A closed residual inequality passes through the actual smooth commuting
squares and joint continuity. All three smooth agreements remain explicit. -/
theorem from_smooth_agreements
    {A E D₀ R V W Z S T : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    (eA : S → A) (eE : T → E) (hA : DenseRange eA) (hE : DenseRange eE)
    (i : E → V) (D : A × E → D₀) (F : A × E → R)
    (jD : D₀ → W) (jF : R → Z)
    (hi : Continuous i) (hD : Continuous (fun p => jD (D p)))
    (hF : Continuous (fun p => jF (F p)))
    (i₀ : T → V) (d₀ : S → T → W) (f₀ : S → T → Z)
    (hi₀ : ∀ s, i (eE s) = i₀ s)
    (hd₀ : ∀ a s, jD (D (eA a,eE s)) = d₀ a s)
    (hf₀ : ∀ a s, jF (F (eA a,eE s)) = f₀ a s)
    (K : ℝ)
    (hs : ∀ a s, ‖i₀ s‖ ^ 2 ≤ 2 * ‖d₀ a s‖ ^ 2 + K + 2 * ‖f₀ a s‖ ^ 2) :
    ∀ a s, ‖i s‖ ^ 2 ≤ 2 * ‖jD (D (a,s))‖ ^ 2 + K +
      2 * ‖jF (F (a,s))‖ ^ 2 := by
  apply ResidualBoundDenseExtension.extend_residual_bound eA eE hA hE
    i (fun p => jD (D p)) (fun p => jF (F p)) hi hD hF K
  intro a s
  rw [hi₀,hd₀,hf₀]
  exact hs a s

/-- The completed residual estimate supplies a uniform physical norm bound on
literal zero-Dirac fixed-curvature fibers. No norm bound is a premise. -/
theorem uniform_on_fiber
    {A E D₀ R V W Z : Type*} [Zero D₀]
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    (i : E → V) (D : A × E → D₀) (F : A × E → R)
    (jD : D₀ → W) (jF : R → Z) (hjD : jD 0 = 0) (K : ℝ)
    (h : ∀ a s, ‖i s‖ ^ 2 ≤ 2 * ‖jD (D (a,s))‖ ^ 2 + K +
      2 * ‖jF (F (a,s))‖ ^ 2) :
    ∀ η, ∃ B : ℝ, 0 ≤ B ∧ ∀ a s, D (a,s)=0 → F (a,s)=η → ‖i s‖≤B := by
  intro η
  refine ⟨Real.sqrt (K+2*‖jF η‖^2),Real.sqrt_nonneg _,?_⟩
  intro a s hD hF
  apply Real.le_sqrt_of_sq_le
  simpa only [hD,hF,hjD,norm_zero,zero_pow (by decide : 2≠0),mul_zero,zero_add]
    using h a s

end IndexTheory.Index.ResidualBoundCompletion
#lint- only unusedArguments simpNF synTaut

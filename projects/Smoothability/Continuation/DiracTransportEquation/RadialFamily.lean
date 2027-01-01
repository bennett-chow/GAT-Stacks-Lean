import Continuation.DiracTransportEquation.LinearFamily
import Continuation.DiracRadialIntegral.RadialIntegral

/-! The Euler transport equation for a radial integral in a varying linear family. -/

noncomputable section
open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]


variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A leading scalar transport law and the literal radial integral give the next transport law.
The identity includes the zero radial vector and arbitrary uniquely differentiable time sets. -/
theorem derivAlongWithin_radialIntegral_linear_family (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {T : ∀ t, A →L[ℝ] V (γ t)} {J : Set ℝ}
    (hT : ∀ a, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, T t a⟩ : TotalSpace F V)) J 1)
    {c : ℝ} (hlead : ∀ a, cov.derivAlongWithin γ (fun t => T t a) J 1 + c • T 1 a = 0)
    (huniq : UniqueDiffWithinAt ℝ J 1)
    (k : ℕ) {f : P → A} {U : Set P} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hf : ContinuousOn f U) {x : P} (hx : x ∈ U) :
    cov.derivAlongWithin γ (fun t => T t (radialIntegral k f (t • x))) J 1 +
      (c + (k + 1 : ℝ)) • T 1 (radialIntegral k f x) = T 1 (f x) := by
  have hd := hasDerivAt_radialIntegral_smul k hU hstar hf hx
  have hp := cov.derivAlongWithin_linear_family_apply hT hd.differentiableAt.differentiableWithinAt
  rw [hd.hasDerivWithinAt.derivWithin huniq] at hp
  simp only [one_smul] at hp
  rw [hp]
  rw [map_sub, (T 1).map_smul (k + 1 : ℝ) (radialIntegral k f x)]
  have hc := hlead (radialIntegral k f x)
  rw [eq_neg_iff_add_eq_zero.mpr hc]
  simp only [add_smul]
  abel

end CovariantDerivative

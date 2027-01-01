import Continuation.SignatureAlongCurve.Hom

/-! Original induced connections and differentiation along curves. -/
noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ I]

theorem derivAlongWithin_clm_section_apply_of_parallel
    (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂)
    (A : ∀ x, V₁ x →L[ℝ] V₂ x) {γ : ℝ → M} {Z : ∀ t, V₁ (γ t)}
    {J : Set ℝ} {t : ℝ}
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂))
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x (A x)) (γ t))
    (hparallel : DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
      I M F₁ V₁ F₂ V₂ cov₁ cov₂ A (γ t) = 0)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ J t)
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F₁))
      (fun s => TotalSpace.mk' F₁ (γ s) (Z s)) J t) :
    cov₂.derivAlongWithin γ (fun s => A (γ s) (Z s)) J t =
      A (γ t) (cov₁.derivAlongWithin γ Z J t) := by
  rw [derivAlongWithin_clm_apply cov₁ cov₂ γ (fun s => A (γ s)) Z
    (hA.comp_mdifferentiableWithinAt t hγ) hZ,
    derivAlongWithin_section _ hγ hA, hparallel, zero_apply, zero_apply, zero_add]

end CovariantDerivative

import Continuation.DiracPartialConnection.PartialConnection

/-! Local finite-order regularity of the original covariant derivative. -/

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- Differentiating a section loses one derivative locally, with no global extension required. -/
theorem ContMDiffCovariantDerivative.contMDiffAt
    {cov : CovariantDerivative I F V} (hcov : ContMDiffCovariantDerivative cov ∞)
    {σ : ∀ x : M, V x} {x : M} {m : ℕ∞} {n : ℕ∞ω}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y => TotalSpace.mk' F y (σ y)) x)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) m
      (fun y => (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x := by
  have h := hcov.contMDiffAt_partial (IP := I) (p := (x, x)) (σ := fun _ => σ)
    (hσ.comp (x, x) contMDiffAt_snd) hmn
  exact h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)

end CovariantDerivative

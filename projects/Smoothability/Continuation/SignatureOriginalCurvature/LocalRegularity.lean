import Continuation.DiracPontryagin.LeviCivitaCurvature

/-! Original local connection regularity and its transfer through differentiable germs. -/

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

def ContMDiffCovariantDerivativeLocally
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : WithTop ℕ∞) : Prop :=
  ∀ ⦃u : Set M⦄, IsOpen u → ContMDiffCovariantDerivativeOn E k cov.toFun u


section Congruence
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- Agreement on differentiable germs in an open set preserves local connection regularity. -/
theorem _root_.ContMDiffCovariantDerivativeOn.congr
    {cov cov' : CovariantDerivative I F V} {n : ℕ∞ω} {u : Set M}
    (hu : IsOpen u) (hc : ContMDiffCovariantDerivativeOn F n cov.toFun u)
    (h : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, x ∈ u → MDiffAt (T% σ) x → cov σ x = cov' σ x) :
    ContMDiffCovariantDerivativeOn F n cov'.toFun u := by
  refine ⟨fun {σ} hσ => ?_⟩
  apply (hc.contMDiff hσ).congr
  intro x hx
  have hd := ((hσ x hx).contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt (by simp)
  exact congrArg (fun z => TotalSpace.mk' (E →L[𝕜] F) x z) (h hx hd).symm
end Congruence

end CovariantDerivative

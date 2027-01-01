module
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-! Regularity of connections determined by the same differentiable germs. -/
public section
open Bundle
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- Agreement on differentiable germs transfers every order of connection regularity. -/
theorem ContMDiffCovariantDerivative.congr {cov cov' : CovariantDerivative I F V}
    {n : ℕ∞ω} (hc : ContMDiffCovariantDerivative cov n)
    (h : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → cov σ x = cov' σ x) :
    ContMDiffCovariantDerivative cov' n := by
  refine ⟨⟨fun {σ} hσ => ?_⟩⟩
  apply (hc.contMDiff.contMDiff hσ).congr
  intro x _
  have hd := (contMDiffOn_univ.mp hσ).mdifferentiable (by simp)
  exact congrArg (fun z => TotalSpace.mk' (E →L[𝕜] F) x z) (h (hd x)).symm

end CovariantDerivative

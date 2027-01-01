/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.Connector

/-! # Reparametrization of covariant differentiation along a curve

The chain rule is proved using the actual connection connector and manifold
differential. It applies to arbitrary differentiable real reparametrizations.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

/-- The actual covariant derivative scales by the derivative of the
reparametrization. No nonvanishing or sign condition is needed. -/
theorem derivAlongWithin_univ_comp (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {Z : ∀ t : ℝ, V (γ t)} {f : ℝ → ℝ} {t : ℝ}
    (hZ : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (f t))
    (hf : DifferentiableAt ℝ f t) :
    cov.derivAlongWithin (fun s => γ (f s)) (fun s => Z (f s)) univ t =
      deriv f t • cov.derivAlongWithin γ Z univ (f t) := by
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t := hf.mdifferentiableAt
  rw [← cov.connector_mfderivWithin_curve (hZ.comp t hf').mdifferentiableWithinAt,
    ← cov.connector_mfderivWithin_curve hZ.mdifferentiableWithinAt]
  simp only [mfderivWithin_univ]
  have hc := mfderiv_comp t hZ hf'
  simp only [Function.comp_def] at hc
  rw [hc, ContinuousLinearMap.comp_apply]
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t ((NormedSpace.fromTangentSpace t).symm 1) =
      deriv f t • ((NormedSpace.fromTangentSpace (f t)).symm 1) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ f t 1 = deriv f t * 1
    rw [mul_one]
    rfl
  rw [hd, map_smul, map_smul]

end CovariantDerivative

import Continuation.DiracLeadingAmplitude.ScalarWeight
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-! Reciprocal-density weighting for the original covariant derivative of any real bundle. -/

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

/-- The actual covariant derivative of a section weighted by a positive scalar's reciprocal
square root. All regularity is local, and the original bundle and connection are retained. -/
theorem inv_sqrt_smul_apply (cov : CovariantDerivative I F V)
    {σ : ∀ y : M, V y} {g : M → ℝ} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : Bundle.TotalSpace F V)) x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) (hpos : 0 < g x) (v : TangentSpace I x) :
    cov (fun y => (Real.sqrt (g y))⁻¹ • σ y) x v =
      (Real.sqrt (g x))⁻¹ • cov σ x v -
        (mvfderiv I g x v / (2 * g x)) • ((Real.sqrt (g x))⁻¹ • σ x) := by
  have hs : Real.sqrt (g x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hweight : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (Real.sqrt (g y))⁻¹) x :=
    (((Real.hasDerivAt_sqrt hpos.ne').differentiableAt).inv hs).mdifferentiableAt.comp x hg
  have h := congrArg (fun A : TangentSpace I x →L[ℝ] V x => A v)
    (cov.isCovariantDerivativeOnUniv.leibniz hσ hweight)
  change cov (fun y => (Real.sqrt (g y))⁻¹ • σ y) x v =
    (Real.sqrt (g x))⁻¹ • cov σ x v +
      mvfderiv I (fun y => (Real.sqrt (g y))⁻¹) x v • σ x at h
  rw [mvfderiv_inv_sqrt_apply hg hpos v, neg_mul, neg_smul, mul_smul] at h
  simpa only [sub_eq_add_neg] using h

end CovariantDerivative

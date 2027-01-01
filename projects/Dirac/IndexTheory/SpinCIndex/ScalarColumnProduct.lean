import IndexTheory.SpinCIndex.ScalarColumnLaplacian
import Mathlib.Algebra.BigOperators.Pi

/-! # One scalar-column calculation on a pair of original algebras

Pairing keeps the same scalar field, tangent directions and geometric
correction. Componentwise differentiation is derived from actual local
regularity before the product algebra is used for the graded trace.
-/

noncomputable section
open DifferentialGeometry Filter
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex
variable {E H M A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedRing A] [NormedAlgebra ℝ A] [NormedRing B] [NormedAlgebra ℝ B]
  {ι : Type*} [Fintype ι]

/-- The same scalar-column expression on a product algebra is exactly the
pair of its original component expressions, with no differential term omitted. -/
theorem scalarColumnExpression_prod
    (ρ : M → ℝ) (e : ι → ∀ y : M, TangentSpace I y)
    (Bp : ι → M → A) (Bm : ι → M → B) (x : M)
    (Z : ι → TangentSpace I x) (Cp : ι → A) (Cm : ι → B)
    (hp : ∀ i, MDifferentiableAt I 𝓘(ℝ, A) (Bp i) x)
    (hm : ∀ i, MDifferentiableAt I 𝓘(ℝ, B) (Bm i) x) :
    scalarColumnExpression I ρ e (fun i y => (Bp i y, Bm i y)) x Z (fun i => (Cp i, Cm i)) =
      (scalarColumnExpression I ρ e Bp x Z Cp, scalarColumnExpression I ρ e Bm x Z Cm) := by
  have hd (i) (X : TangentSpace I x) :
      mvfderiv I (fun y => (Bp i y, Bm i y)) x X =
        (mvfderiv I (Bp i) x X, mvfderiv I (Bm i) x X) := by
    have hf := (hp i).prodMk_space (hm i)
    apply Prod.ext
    · have h := (mdifferentiableAt_const (c := ContinuousLinearMap.fst ℝ A B)).mvfderiv_clm_apply hf
      rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
      exact (congrArg (fun T => T X) h).symm
    · have h := (mdifferentiableAt_const (c := ContinuousLinearMap.snd ℝ A B)).mvfderiv_clm_apply hf
      rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
      exact (congrArg (fun T => T X) h).symm
  apply Prod.ext <;> simp [scalarColumnExpression, hd, Prod.fst_sum, Prod.snd_sum]

/-- Neighborhood trace cancellation can therefore be applied to the paired
original expressions and the SAME pair of potentials. -/
theorem trace_scalarColumnExpression_prod_sub_potential (τ : (A × B) →L[ℝ] ℝ)
    (ρ : M → ℝ) (e : ι → ∀ y : M, TangentSpace I y)
    (Bp : ι → M → A) (Bm : ι → M → B) (x : M)
    (Z : ι → TangentSpace I x) (Cp : ι → A) (Cm : ι → B) (Kp : A) (Km : B)
    (hp : ∀ i, MDifferentiableAt I 𝓘(ℝ, A) (Bp i) x)
    (hm : ∀ i, MDifferentiableAt I 𝓘(ℝ, B) (Bm i) x)
    (hτone : τ 1 = 0)
    (hτB : ∀ i, (fun y => τ (Bp i y, Bm i y)) =ᶠ[𝓝 x] fun _ => 0)
    (hτC : ∀ i, τ (Cp i, Cm i) = 0) (hτK : τ (Kp, Km) = 0) :
    τ (scalarColumnExpression I ρ e Bp x Z Cp - Kp * (ρ x • 1),
      scalarColumnExpression I ρ e Bm x Z Cm - Km * (ρ x • 1)) =
      ρ x * ∑ i, τ (Bp i x * Bp i x, Bm i x * Bm i x) := by
  have h := trace_scalarColumnExpression_sub_potential I τ ρ e
    (fun i y => (Bp i y, Bm i y)) x Z (fun i => (Cp i, Cm i)) (Kp, Km)
    (fun i => (hp i).prodMk_space (hm i)) hτone hτB hτC hτK
  rw [scalarColumnExpression_prod I ρ e Bp Bm x Z Cp Cm hp hm] at h
  exact h

end IndexTheory.SpinCIndex

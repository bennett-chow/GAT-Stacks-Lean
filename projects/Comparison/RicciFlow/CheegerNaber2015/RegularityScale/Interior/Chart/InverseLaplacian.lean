/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination
import Mathlib.Data.Matrix.Basic

/-! # Differentiating a pointwise matrix inverse with the geometric Laplacian -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product rule applied to both inverse matrices. No matrix derivatives
or inverse outside the domain enter this identity. -/
theorem laplacian_inverse_entries (g : SmoothRiemannianMetric I M)
    (G A : ι → ι → M → ℝ) (hG : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (G i j))
    (hA : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (A i j))
    (hinv : ∀ z : M, let P : Matrix ι ι ℝ := fun i j => G i j z
      let Q : Matrix ι ι ℝ := fun i j => A i j z
      P * Q = 1 ∧ Q * P = 1) (z : M) (i j : ι) :
    laplacian (LeviCivita g) g (G i j) z =
      -(∑ b, (∑ a, (G i a z * laplacian (LeviCivita g) g (A a b) z +
        2 * g.inner z (gradFun g (G i a) z) (gradFun g (A a b) z))) * G b j z) := by
  let P : Matrix ι ι ℝ := fun a b => G a b z
  let Q : Matrix ι ι ℝ := fun a b => A a b z
  let D : Matrix ι ι ℝ := fun a b => laplacian (LeviCivita g) g (G a b) z
  let T : Matrix ι ι ℝ := fun c b => ∑ a, (G c a z * laplacian (LeviCivita g) g (A a b) z +
    2 * g.inner z (gradFun g (G c a) z) (gradFun g (A a b) z))
  have hprod (c b : ι) :
      (fun y : M => ∑ a, G c a y * A a b y) = fun _ => if c = b then (1 : ℝ) else 0 := by
    funext y
    have hs := congrArg (fun B : Matrix ι ι ℝ => B c b) (hinv y).1
    change (∑ a, G c a y * A a b y) = (1 : Matrix ι ι ℝ) c b at hs
    simpa only [Matrix.one_apply] using hs
  have heq : D * Q = -T := by
    ext c b
    have hs := laplacian_finset_sum_at (LeviCivita g) g Finset.univ
      (f := fun a y => G c a y * A a b y) (x := z)
      (fun a _ => Filter.Eventually.of_forall fun y =>
        ((hG c a).mul (hA a b)).mdifferentiableAt (by simp))
      (fun a _ => (gradientFun_contMDiffAt g ((hG c a).mul (hA a b)).contMDiffAt).mdifferentiableAt
        (by simp))
    rw [hprod, laplacian_const] at hs
    have hm (a : ι) := laplacian_mul_at (LeviCivita g) g (x := z)
      (Filter.Eventually.of_forall fun _ => (hG c a).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun _ => (hA a b).mdifferentiableAt (by simp))
      ((gradientFun_contMDiffAt g (hG c a).contMDiffAt).mdifferentiableAt (by simp))
      ((gradientFun_contMDiffAt g (hA a b).contMDiffAt).mdifferentiableAt (by simp))
    rw [Matrix.mul_apply, Matrix.neg_apply]
    apply eq_neg_of_add_eq_zero_left
    dsimp only [T, D, Q]
    rw [← Finset.sum_add_distrib, hs]
    apply Finset.sum_congr rfl
    intro a _
    rw [hm a, gradient_eq_gradFun, gradient_eq_gradFun]
    ring
  have hId : D = -(T * P) := by
    calc
      D = D * (Q * P) := by rw [(hinv z).2, Matrix.mul_one]
      _ = -(T * P) := by rw [← Matrix.mul_assoc, heq, Matrix.neg_mul]
  exact congrArg (fun B : Matrix ι ι ℝ => B i j) hId

end DifferentialGeometry

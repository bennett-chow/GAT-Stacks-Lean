/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.GramDeterminant
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # The actual metric-gradient factor in adapted coordinate densities -/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Manifold.Coarea
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A coordinate vector on which the actual differential is one forces a
strictly positive actual squared gradient norm. -/
theorem gradient_norm_sq_pos_of_coordinate (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) (v : TangentSpace I x)
    (hv : mvfderiv (I := I) f x v = 1) :
    0 < g.inner x (gradientFun g f x) (gradientFun g f x) := by
  apply g.pos
  intro hz
  have h := inner_gradientFun g f x v
  rw [hv, hz, map_zero] at h
  simp at h

/-- In a basis adapted to the actual differential of f, the full metric Gram
determinant times the squared actual gradient norm equals the induced level
Gram determinant. -/
theorem gram_det_mul_gradient_norm_sq (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace I x))
    (hhead : mvfderiv (I := I) f x (b 0) = 1)
    (htail : ∀ i : Fin n, mvfderiv (I := I) f x (b i.succ) = 0) :
    (Matrix.of fun i j => g.inner x (b i) (b j)).det *
      g.inner x (gradientFun g f x) (gradientFun g f x) =
      (Matrix.of fun i j : Fin n => g.inner x (b i.succ) (b j.succ)).det := by
  apply gram_det_mul_dual_norm_sq (g.inner x).toBilinForm b (gradientFun g f x)
  · change g.inner x (gradientFun g f x) (b 0) = 1
    rw [inner_gradientFun, hhead]
  · intro i
    change g.inner x (gradientFun g f x) (b i.succ) = 0
    rw [inner_gradientFun, htail]
  · exact (gradient_norm_sq_pos_of_coordinate g f x (b 0) hhead).ne'

/-- Exact positive density law in an adapted tangent basis: full volume density
is induced level density divided by the actual metric gradient norm. -/
theorem sqrt_gram_det_eq_level_density_div_gradient_norm (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace I x))
    (hhead : mvfderiv (I := I) f x (b 0) = 1)
    (htail : ∀ i : Fin n, mvfderiv (I := I) f x (b i.succ) = 0) :
    Real.sqrt (Matrix.of fun i j => g.inner x (b i) (b j)).det =
      Real.sqrt (Matrix.of fun i j : Fin n => g.inner x (b i.succ) (b j.succ)).det /
        Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) := by
  have hp := gradient_norm_sq_pos_of_coordinate g f x (b 0) hhead
  have htd : 0 ≤ (Matrix.of fun i j : Fin n => g.inner x (b i.succ) (b j.succ)).det :=
    (posSemidef_bilin_gram (g.inner x).toBilinForm (g.symm x)
      (metric_inner_self_nonneg g x) (fun i : Fin n => b i.succ)).det_nonneg
  have he := sqrt_gram_det_mul_dual_norm (g.inner x).toBilinForm b (gradientFun g f x)
    (by change g.inner x (gradientFun g f x) (b 0) = 1
        rw [inner_gradientFun, hhead])
    (by intro i
        change g.inner x (gradientFun g f x) (b i.succ) = 0
        rw [inner_gradientFun, htail]) hp htd
  exact (eq_div_iff (Real.sqrt_pos.mpr hp).ne').mpr he

end RicciFlow.Analysis.Manifold.Coarea

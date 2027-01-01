/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.Hessian
import RicciFlow.Geometry.Metric.TensorCoordinates
import RicciFlow.Analysis.Inequalities.WeightedCauchySchwarz
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
/-! # Sharp gradient estimate for profile and gradient energies

The estimate is intrinsic and has no dimension loss. A scalar profile needs
only differentiability at the point of evaluation. The smooth spatial field
supplies its actual gradient and Hessian, including the zero-weight case.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Sharp gradient estimate for a scalar composition square plus gradient energy. -/
theorem gradient_comp_sq_add_gradient_sq_le (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {φ : ℝ → ℝ} {x : M}
    (hφ : DifferentiableAt ℝ φ (f x)) {b : ℝ} (hb : 0 ≤ b) :
    let F := fun y => φ (f y) ^ 2 +
      b * g.inner y (gradientFun g f y) (gradientFun g f y)
    g.inner x (gradientFun g F x) (gradientFun g F x) ≤
      4 * (φ (f x) ^ 2 + b * g.inner x (gradientFun g f x) (gradientFun g f x)) *
        (deriv φ (f x) ^ 2 * g.inner x (gradientFun g f x) (gradientFun g f x) +
          b * normSq0S g x 2 (hessTensorAt g f x)) := by
  classical
  dsimp only
  let V := gradientFun g f x
  let N := fun y => g.inner y (gradientFun g f y) (gradientFun g f y)
  let F := fun y => φ (f y) ^ 2 + b * N y
  have hN : ContMDiff I 𝓘(ℝ) ∞ N := by
    have h := normGradSqFun_contMDiff g hf
    change ContMDiff I 𝓘(ℝ) ∞
      (fun y => g.inner y (gradFun g f y) (gradFun g f y)) at h
    simpa only [← gradient_eq_gradFun] using h
  have hfd := hf.mdifferentiable (by simp) x
  have hNd := hN.mdifferentiable (by simp) x
  have hφsq : DifferentiableAt ℝ (fun z => φ z ^ 2) (f x) := by
    simpa only [Pi.pow_def] using hφ.pow 2
  have hφd : MDifferentiableAt I 𝓘(ℝ) (fun y => φ (f y) ^ 2) x := by
    simpa only [Function.comp_def] using hφsq.mdifferentiableAt.comp x hfd
  have hbd : MDifferentiableAt I 𝓘(ℝ) (fun y => b * N y) x := by
    simpa only [Pi.mul_def] using (mdifferentiableAt_const (c := b)).mul hNd
  have hcoef : deriv (fun z => φ z ^ 2) (f x) = 2 * φ (f x) * deriv φ (f x) := by
    simpa only [Pi.pow_def, show 2 - 1 = (1 : ℕ) from rfl, pow_one, Nat.cast_ofNat]
      using (hφ.hasDerivAt.pow 2).deriv
  have hgrad : gradientFun g F x =
      (2 * φ (f x) * deriv φ (f x)) • V + b • gradientFun g N x := by
    rw [show F = (fun y => φ (f y) ^ 2 + b * N y) from rfl,
      gradientFun_add g hφd hbd,
      gradientFun_comp g hφsq hfd, hcoef]
    congr 1
    exact gradientFun_const_smul g b hNd
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  let v := fun i => g.inner x V (basis i)
  let A := fun i j => hessFun g f x (basis j) (basis i)
  have hHv (j) : hessFun g f x (basis j) V = ∑ i, v i * A i j := by
    conv_lhs => arg 2; rw [← basis.sum_repr V]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [basis_repr_eq_inner_of_orthonormal g basis hON]
    rfl
  have hcoord (j) : g.inner x (gradientFun g F x) (basis j) =
      2 * (φ (f x) * deriv φ (f x) * v j + b * ∑ i, v i * A i j) := by
    rw [hgrad]
    simp only [map_add, add_apply, map_smul,
      smul_apply, smul_eq_mul]
    rw [inner_gradientFun g N x (basis j), mvfderiv_gradient_norm_sq g hf,
      hessTensorAt_apply, hHv]
    dsimp only [v, V]
    ring
  have hnorm : normSq0S g x 2 (hessTensorAt g f x) = ∑ j, ∑ i, A i j ^ 2 := by
    rw [normSq0S_two_eq_sum_sq_of_orthonormal g basis hON]
    rfl
  have h := Finset.sum_sq_add_mul_sum_mul_le Finset.univ Finset.univ
    v v A (φ (f x)) (deriv φ (f x)) hb
  change g.inner x (gradientFun g F x) (gradientFun g F x) ≤ _
  rw [inner_self_eq_sum_sq_of_orthonormal g basis hON]
  simp_rw [hcoord, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Finset.mul_sum]
  rw [hnorm]
  change _ ≤ 4 * (φ (f x) ^ 2 + b * g.inner x V V) *
    (deriv φ (f x) ^ 2 * g.inner x V V + b * ∑ j, ∑ i, A i j ^ 2)
  rw [inner_self_eq_sum_sq_of_orthonormal g basis hON]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
end DifferentialGeometry.Geometry.Operator

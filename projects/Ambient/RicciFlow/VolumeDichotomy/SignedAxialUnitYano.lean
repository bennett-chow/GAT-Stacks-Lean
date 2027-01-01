/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialYano

/-! # Yano's identity for a locally unit field

In an orthonormal frame with first vector n, the lower matrix represents
B₀(Y)=∇_Y n on n-perp. It need not be symmetric.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- The local unit-field version of Yano's identity has precisely tr(B₀²),
with no longitudinal acceleration contribution and no symmetry assumption. -/
theorem unit_axial_yano_identity
    (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M) {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hb : b 0 = n x)
    (hunit : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1) :
    ricciTensor g x (n x) (n x) =
      divergence (metricCov g) (fun y => projectedEvolutionFieldDerivative g n n y) x -
      mvfderiv I (fun y => divergence (metricCov g) (fun z => n z) y) x (n x) -
      Matrix.trace ((axialDerivativeMatrix g n x (fun i => b i)).submatrix Fin.succ Fin.succ *
        (axialDerivativeMatrix g n x (fun i => b i)).submatrix Fin.succ Fin.succ) := by
  classical
  have hdim : Module.finrank ℝ E = d + 1 := by
    change Module.finrank ℝ (TangentSpace I x) = d + 1
    simpa using Module.finrank_eq_card_basis b
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let A := (metricCov g (fun y => n y) x).toLinearMap
  have hr (v : TangentSpace I x) (i : Fin (d + 1)) :
      b.repr v i = g.inner x v (b i) := by
    have h := congrArg (fun w => g.inner x w (b i)) (b.sum_repr v)
    simpa only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul,
      hON, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  have hm : LinearMap.toMatrix b b A = axialDerivativeMatrix g n x (fun i => b i) := by
    ext i j
    simpa only [LinearMap.toMatrix_apply, axialDerivativeMatrix, A,
      ContinuousLinearMap.coe_coe] using hr (A (b j)) i
  have ht : LinearMap.trace ℝ (TangentSpace I x) (A*A) =
      Matrix.trace (axialDerivativeMatrix g n x (fun i => b i) *
        axialDerivativeMatrix g n x (fun i => b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_mul, hm]
  have hy := axial_yano_identity g n x
  change ricciTensor g x (n x) (n x) = _ - _ - LinearMap.trace ℝ (TangentSpace I x) (A*A) at hy
  rw [ht, unit_axial_derivative_trace_square g n x (fun i => b i) hb hunit] at hy
  exact hy

end RicciFlow.VolumeDichotomy

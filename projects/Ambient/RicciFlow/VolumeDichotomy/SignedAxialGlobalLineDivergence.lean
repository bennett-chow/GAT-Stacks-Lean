/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiBlocks
import RicciFlow.VolumeDichotomy.SignedAxialGaussian

/-! # Recovering the invariant axial flux from the spectral line tensor -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Differentiating n♭⊗n♭ retains exactly its two genuine n-derivative terms. -/
theorem axial_line_tensor_derivative
    (g : SmoothRiemannianMetric I M)
    (n X U V : SmoothTangentField (I := I) (M := M)) (x : M) :
    metricNabla0S g (bianchiLineTensor g n) x ![X x,U x,V x] =
      g.inner x (metricCov g (fun y => n y) x (X x)) (U x) * g.inner x (n x) (V x) +
      g.inner x (n x) (U x) * g.inner x (metricCov g (fun y => n y) x (X x)) (V x) := by
  have hU := (LeviCivita_isMetricCompatible g).apply n.mdifferentiableAt U.mdifferentiableAt (X x)
  have hV := (LeviCivita_isMetricCompatible g).apply n.mdifferentiableAt V.mdifferentiableAt (X x)
  change mvfderiv I (fun y => g.inner y (n y) (U y)) x (X x) =
    g.inner x (metricCov g (fun y => n y) x (X x)) (U x) +
      g.inner x (n x) (metricCov g (fun y => U y) x (X x)) at hU
  change mvfderiv I (fun y => g.inner y (n y) (V y)) x (X x) =
    g.inner x (metricCov g (fun y => n y) x (X x)) (V x) +
      g.inner x (n x) (metricCov g (fun y => V y) x (X x)) at hV
  have hp := DifferentialGeometry.Geometry.Operator.mvfderiv_mul (X x)
    ((DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g n U).mdifferentiableAt
      (by simp))
    ((DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g n V).mdifferentiableAt
      (by simp))
  rw [metricNabla_twoTensor_moving_frame g (bianchiLineTensor g n) X U V x]
  simp_rw [bianchiLineTensor_apply]
  rw [hp, hU, hV]
  ring

/-- The actual divergence of the rank-one line tensor is the metric dual of
q+Hn. This formula has no unit or symmetry hypothesis on ∇n. -/
theorem axial_line_tensor_divergence
    (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (V : TangentSpace I x) :
    covDiv0SField g (bianchiLineTensor g n) x ![V] =
      g.inner x (projectedEvolutionFieldDerivative g n n x) V +
        axialDivergence g n x * g.inner x (n x) V := by
  classical
  choose B hB using fun i : Fin d => ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (b i)
  obtain ⟨W,hW⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x V
  have hc (v : TangentSpace I x) (i) : b.coord i v = g.inner x (b i) v := by
    simpa using coord_eq_sum_inverseMetric_mul_inner g x b
      (fun i j => if i = j then 1 else 0) (metricInverseInBasis_of_orthonormal g b hON) i v
  have hex : (∑ i, g.inner x (n x) (b i) • b i) = n x := by
    simp_rw [g.symm x (n x), ← hc (n x)]
    exact b.sum_repr (n x)
  have hH : (∑ i, g.inner x (metricCov g (fun y => n y) x (b i)) (b i)) =
      axialDivergence g n x := by
    symm
    change LinearMap.trace ℝ (TangentSpace I x)
      (metricCov g (fun y => n y) x).toLinearMap = _
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    unfold Matrix.trace Matrix.diag
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.toMatrix_apply]
    change b.coord i (metricCov g (fun y => n y) x (b i)) = _
    rw [hc, g.symm]
  rw [covDiv_twoTensor_eq_sum_orthonormal g (bianchiLineTensor g n) x b hON V]
  have hi i := axial_line_tensor_derivative g n (B i) (B i) W x
  simp only [hB, hW] at hi
  simp_rw [hi]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hH]
  have hq : (∑ i, g.inner x (n x) (b i) *
      g.inner x (metricCov g (fun y => n y) x (b i)) V) =
      g.inner x (projectedEvolutionFieldDerivative g n n x) V := by
    calc
      _ = g.inner x (metricCov g (fun y => n y) x
          (∑ i, g.inner x (n x) (b i) • b i)) V := by
        simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      _ = _ := by rw [hex]; rfl
  rw [hq, add_comm]

end RicciFlow.VolumeDichotomy

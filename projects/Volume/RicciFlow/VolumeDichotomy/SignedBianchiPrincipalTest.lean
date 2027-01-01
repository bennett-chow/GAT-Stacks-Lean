/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipal
import RicciFlow.VolumeDichotomy.SignedBianchiGaussianWeak
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

/-! # First-order control of the actual centered-block weak contribution -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Exact norm of the differential-of-test tensor used by compact IBP. -/
theorem bianchi_differential_test_normSq
    (g : SmoothRiemannianMetric I M) (a : C^∞⟮I, M; ℝ⟯)
    (X : SmoothTangentField (I := I) (M := M)) (x : M)
    (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) :
    let L := partialEval0SField (metricTensorField g) X
    normSq0S g x 2 (bianchiDifferentialTestTensor a L x) =
      normGradSqFun g a x * g.inner x (X x) (X x) := by
  dsimp only
  let L := partialEval0SField (metricTensorField g) X
  rw [normSq0S_eq_inner, bianchi_differential_test_pairing g a X x basis ho,
    bianchiDifferentialTestTensor_apply]
  rw [partialEval0SField_apply, tensor0S_curry_apply_cons]
  change mvfderiv I a x (gradFun g a x) * metricTensorField g x ![X x,X x] = _
  rw [metricTensorField_apply, ← inner_gradientFun g a x (gradFun g a x)]
  rfl

/-- At an actual ordered principal frame the div(C0) weak density is bounded
by the genuine lower gap times first derivatives of the cutoff and test.
There is no lower-distinctness or derivative-of-C0 hypothesis. -/
theorem bianchi_principal_weak_density_bound
    (g : SmoothRiemannianMetric I M)
    (ν n X : SmoothTangentField (I := I) (M := M)) (w b a : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 3 = n x) (μ : Fin 3 → ℝ)
    (hdiag : pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal μ)
    (hw : w x = μ 2) (hb : b x = μ 0 + μ 1) (horder : μ 0 ≤ μ 1) :
    let C := bianchiCenteredLowerTensor g ν n w b x
    let N := metricNabla0S g (partialEval0SField (metricTensorField g) X) x
    |a x * inner0S g x 2 N C + C ![gradFun g a x,X x]| ≤
      (μ 1 - μ 0) * (|a x| * Real.sqrt (normSq0S g x 2 N) +
        Real.sqrt (normGradSqFun g a x) * Real.sqrt (g.inner x (X x) (X x))) := by
  dsimp only
  let C := bianchiCenteredLowerTensor g ν n w b x
  let N := metricNabla0S g (partialEval0SField (metricTensorField g) X) x
  let L := partialEval0SField (metricTensorField g) X
  have hc : Real.sqrt (normSq0S g x 2 C) ≤ μ 1 - μ 0 :=
    bianchi_centered_lower_principal_norm_le_gap g ν n w b x basis ho hν hn μ hdiag hw hb horder
  have hN : |inner0S g x 2 N C| ≤ Real.sqrt (normSq0S g x 2 N) * (μ 1 - μ 0) :=
    (abs_inner0S_le g x 2 N C).trans
      (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))
  have hdim : Module.finrank ℝ E = 4 := by
    change Module.finrank ℝ (TangentSpace I x) = 4
    simpa using Module.finrank_eq_card_basis basis
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let B := smoothOrthoFrameBasis g x
  have hB (i j) : g.inner x (B i) (B j) = if i = j then 1 else 0 := by
    simpa only [B, smoothOrthoFrameBasis_apply] using
      smoothOrthoFrame_orthonormal_at_center g x i j
  have hD : |C ![gradFun g a x,X x]| ≤
      (Real.sqrt (normGradSqFun g a x) * Real.sqrt (g.inner x (X x) (X x))) *
        (μ 1 - μ 0) := by
    rw [← bianchi_differential_test_pairing g a X x B hB C]
    have hi := (abs_inner0S_le g x 2 (bianchiDifferentialTestTensor a L x) C).trans
      (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))
    rw [bianchi_differential_test_normSq g a X x B hB,
      Real.sqrt_mul (normGradSqFun_nonneg g a x)] at hi
    exact hi
  calc
    _ ≤ |a x| * |inner0S g x 2 N C| + |C ![gradFun g a x,X x]| := by
      simpa only [abs_mul] using (abs_add_le (a x * inner0S g x 2 N C)
        (C ![gradFun g a x,X x]))
    _ ≤ |a x| * (Real.sqrt (normSq0S g x 2 N) * (μ 1 - μ 0)) +
        (Real.sqrt (normGradSqFun g a x) * Real.sqrt (g.inner x (X x) (X x))) *
          (μ 1 - μ 0) := add_le_add (mul_le_mul_of_nonneg_left hN (abs_nonneg _)) hD
    _ = _ := by ring

end RicciFlow.VolumeDichotomy

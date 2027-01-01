/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationScalar
import RicciFlow.VolumeDichotomy.SignedBianchiHorizontal
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTestField

/-! # Actual horizontal mixed cancellation with the radial acceleration retained -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Actual metric-gradient pairing, in the directional derivative convention. -/
theorem axial_mixed_gradient_pairing (g : SmoothRiemannianMetric I M)
    (a : C^∞⟮I, M; ℝ⟯) (x : M) (V : TangentSpace I x) :
    g.inner x (gradFun g a x) V = mvfderiv I a x V := by
  have heq : gradFun g a x = gradientFun g a x := by
    unfold gradFun gradientFun mvfderiv
    rfl
  rw [heq, inner_gradientFun]

omit [T2Space M] in
/-- The actual P0 grad w test is horizontal to both distinguished axes. -/
theorem axial_mixed_projected_gradient_horizontal (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) (x : M)
    (hν : g.inner x (ν x) (ν x) = 1) (hn : g.inner x (n x) (n x) = 1)
    (hνn : g.inner x (ν x) (n x) = 0) :
    g.inner x (ν x) (bianchiProjectedTopGradient g ν n w x) = 0 ∧
    g.inner x (n x) (bianchiProjectedTopGradient g ν n w x) = 0 := by
  have hnν : g.inner x (n x) (ν x) = 0 := (g.symm x _ _).trans hνn
  simp only [bianchiProjectedTopGradient_apply]
  constructor <;>
    simp only [map_sub, map_smul, smul_eq_mul, hν, hn, hνn, hnν] <;> ring

omit [T2Space M] in
/-- The actual projected gradient expressed by directional scalar derivatives. -/
theorem axial_mixed_projected_gradient_eq (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) (x : M) :
    bianchiProjectedTopGradient g ν n w x = gradFun g w x -
      mvfderiv I w x (ν x) • ν x - mvfderiv I w x (n x) • n x := by
  rw [bianchiProjectedTopGradient_apply, g.symm x (ν x) (gradFun g w x),
    g.symm x (n x) (gradFun g w x), axial_mixed_gradient_pairing, axial_mixed_gradient_pairing]

/-- Exact horizontal cancellation in the signed-core plus signed-ray terms.
The two divergence operands and the normal acceleration are the genuine
ambient tensors and fields. -/
theorem axial_horizontal_mixed_bianchi_cancellation (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : g.inner x (ν x) (ν x) = 1) (hn : g.inner x (n x) (n x) = 1)
    (hνn : g.inner x (ν x) (n x) = 0) (hden : w x - b x / 2 ≠ 0) :
    let Y := bianchiProjectedTopGradient g ν n w x
    let a := w x - b x / 2
    4*g.inner x (gradFun g b x) Y +
      8*w x*g.inner x (projectedEvolutionFieldDerivative g n n x) Y =
      (-2*b x/a)*g.inner x (gradFun g b x) Y -
      (8*w x/a)*covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![Y] +
      (8*w x/a)*(covDiv0SField g (signedPlaneTensor g ν) x ![Y] +
        (b x/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) Y) := by
  intro Y a
  have hY := axial_mixed_projected_gradient_horizontal g ν n w x hν hn hνn
  have hbhalf : mvfderiv I (fun y => b y/2) x Y =
      g.inner x (gradFun g b x) Y / 2 := by
    have hf : (fun y => b y/2) = fun y => (1/2 : ℝ)*b y := by funext y; ring
    rw [hf, mvfderiv_const_mul_apply (1/2) Y (b.contMDiff.mdifferentiableAt (by simp)),
      axial_mixed_gradient_pairing]
    ring
  have hB := signedPlaneTensor_horizontal_bianchi g ν n w b x Y basis hON hY.1 hY.2
  rw [hbhalf] at hB
  have hQ : g.inner x (projectedEvolutionFieldDerivative g n n x) Y =
      (-g.inner x (gradFun g b x) Y / 2 -
        covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![Y] +
        covDiv0SField g (signedPlaneTensor g ν) x ![Y] +
        (b x/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) Y) / a := by
    apply (eq_div_iff hden).2
    simpa only [mul_comm, neg_div, a] using hB
  rw [hQ]
  field_simp [hden, a]
  ring

omit [T2Space M] in
/-- The actual mixed residual has the paper's geometric O(|b||dw||db|) bound. -/
theorem axial_horizontal_mixed_residual_abs_le (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) (x : M)
    (hν : g.inner x (ν x) (ν x) = 1) (hn : g.inner x (n x) (n x) = 1)
    (hνn : g.inner x (ν x) (n x) = 0) (δ : ℝ) (hδ : 0 < δ)
    (hden : δ ≤ w x - b x / 2) :
    |(-2*b x/(w x - b x / 2))*g.inner x (gradFun g b x)
      (bianchiProjectedTopGradient g ν n w x)| ≤
      (2/δ)*|b x| *Real.sqrt (normGradSqFun g w x)*Real.sqrt (normGradSqFun g b x) := by
  let Y := bianchiProjectedTopGradient g ν n w x
  have hc := axial_mixed_coefficient_abs_le (w x) (b x) δ hδ hden
  rw [axial_mixed_coefficient_identity (w x) (b x) (hδ.trans_le hden).ne'] at hc
  have hi := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
    g x (gradFun g b x) Y
  have hY := bianchiProjectedTopGradient_norm_le g ν n w x hν hn hνn
  have hbi : |g.inner x (gradFun g b x) Y| ≤
      Real.sqrt (normGradSqFun g b x)*Real.sqrt (normGradSqFun g w x) :=
    hi.trans (mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _))
  rw [abs_mul]
  calc
    _ ≤ (2*|b x|/δ)*(Real.sqrt (normGradSqFun g b x)*Real.sqrt (normGradSqFun g w x)) :=
      mul_le_mul hc hbi (abs_nonneg _) (by positivity)
    _ = _ := by ring

end RicciFlow.VolumeDichotomy

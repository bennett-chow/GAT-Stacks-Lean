/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationHorizontal
import RicciFlow.VolumeDichotomy.SignedAxialGaussian

/-! # The exact first-order residual entering compact signed-ray -/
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem mixed_one_form_smul (x : M) (A : Tensor0SSpace 1 I x)
    (V : TangentSpace I x) (c : ℝ) : A ![c • V] = c*A ![V] := by
  have hv : (fun i : Fin 1 => c • (![V] i)) = ![c • V] := by
    funext i; fin_cases i; rfl
  have h := A.toMultilinearMap.map_smul_univ (fun _ : Fin 1 => c) ![V]
  rw [hv] at h
  simpa using h

omit [I.Boundaryless] [T2Space M] in
/-- D0 is the actual covector db−(b/w)dw after raising its index. -/
theorem axial_mixed_defect_gradient_pairing (g : SmoothRiemannianMetric I M)
    (w b : C^∞⟮I, M; ℝ⟯) (x : M) (V : TangentSpace I x) :
    g.inner x (axialMixedDefectGradient g w b x) V =
      mvfderiv I b x V-(b x/w x)*mvfderiv I w x V := by
  unfold axialMixedDefectGradient
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, axial_mixed_gradient_pairing]

omit [I.Boundaryless] [T2Space M] in
/-- The exact differential identity is also an equality of actual gradient vectors. -/
theorem axial_mixed_omega_gradient (g : SmoothRiemannianMetric I M)
    (w b om : C^∞⟮I, M; ℝ⟯) (k : ℝ) (x : M) (hw : w x ≠ 0)
    (hω : (om : M → ℝ) =ᶠ[𝓝 x] fun y => 4 * (w y) ^ 2 - k * b y / w y) :
    gradFun g om x = (8*w x) • gradFun g w x -
      (k/w x) • axialMixedDefectGradient g w b x := by
  apply metricFlatLinear_injective g x
  ext V
  change g.inner x (gradFun g om x) V =
    g.inner x ((8*w x) • gradFun g w x-(k/w x) • axialMixedDefectGradient g w b x) V
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    axial_mixed_gradient_pairing, axial_mixed_defect_gradient_pairing]
  exact axial_mixed_omega_differential w b om k x hw hω V

/-- The divergence of C0 is tested against exactly the frozen Bianchi field
Z=ζ P0 grad w, ζ=8w/(w−b/2); its radial acceleration error is retained. -/
theorem axial_horizontal_mixed_cancellation_with_Z (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b ζ : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : g.inner x (ν x) (ν x) = 1) (hn : g.inner x (n x) (n x) = 1)
    (hνn : g.inner x (ν x) (n x) = 0) (hden : w x - b x / 2 ≠ 0)
    (hζ : (ζ : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    let Y := bianchiProjectedTopGradient g ν n w x
    let Z := bianchiHorizontalTestField g ν n w ζ x
    4*g.inner x (gradFun g b x) Y +
      8*w x*g.inner x (projectedEvolutionFieldDerivative g n n x) Y =
      (-2*b x/(w x - b x / 2))*g.inner x (gradFun g b x) Y -
      covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![Z] +
      covDiv0SField g (signedPlaneTensor g ν) x ![Z] +
      (b x/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) Z := by
  intro Y Z
  have h := axial_horizontal_mixed_bianchi_cancellation g ν n w b x basis hON hν hn hνn hden
  dsimp only at h
  have hζx : ζ x = 8*w x/(w x - b x / 2) := hζ.self_of_nhds
  change _ = _ - covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![ζ x • Y] +
    covDiv0SField g (signedPlaneTensor g ν) x ![ζ x • Y] +
    (b x/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) (ζ x • Y)
  rw [mixed_one_form_smul, mixed_one_form_smul, hζx]
  simp only [map_smul, smul_eq_mul]
  nlinarith only [h]

/-- The first-order terms from signed-core and signed-ray before cancellation. -/
def axialMixedRayFirstOrder (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (w b om : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ :=
  4*g.inner x (gradFun g w x) (gradFun g b x) +
    g.inner x (gradFun g om x) (axialYanoFlux g n x)

/-- Every residual is an actual operand in signed-ray. Z is the precise
C0 test; the ν derivatives, ν acceleration, D0 and axial H terms remain explicit. -/
def axialMixedRayResidual (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M))
    (w b ζ : C^∞⟮I, M; ℝ⟯) (k : ℝ) (x : M) : ℝ :=
  let Y := bianchiProjectedTopGradient g ν n w x
  let Z := bianchiHorizontalTestField g ν n w ζ x
  let q := projectedEvolutionFieldDerivative g n n x
  let D := axialMixedDefectGradient g w b x
  (-2*b x/(w x - b x / 2))*g.inner x (gradFun g b x) Y -
    covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![Z] +
    covDiv0SField g (signedPlaneTensor g ν) x ![Z] +
    (b x/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) Z +
    4*mvfderiv I w x (ν x)*mvfderiv I b x (ν x) +
    4*mvfderiv I w x (n x)*mvfderiv I b x (n x) +
    8*w x*mvfderiv I w x (ν x)*g.inner x (ν x) q -
    (k/w x)*g.inner x D q -
    (8*w x*mvfderiv I w x (n x)-(k/w x)*g.inner x D (n x))*axialDivergence g n x

/-- Actual horizontal Bianchi cancellation gives the complete pointwise
first-order signed-ray residual, with no dropped radial or axial term. -/
theorem axial_mixed_ray_first_order_eq_residual (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b om ζ : C^∞⟮I, M; ℝ⟯)
    (k : ℝ) (x : M)
    (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : g.inner x (ν x) (ν x) = 1)
    (hn : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1)
    (hνn : g.inner x (ν x) (n x) = 0) (hw : w x ≠ 0) (hden : w x - b x / 2 ≠ 0)
    (hω : (om : M → ℝ) =ᶠ[𝓝 x] fun y => 4 * (w y) ^ 2 - k * b y / w y)
    (hζ : (ζ : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    axialMixedRayFirstOrder g n w b om x = axialMixedRayResidual g ν n w b ζ k x := by
  let Y := bianchiProjectedTopGradient g ν n w x
  let q := projectedEvolutionFieldDerivative g n n x
  have hqn : g.inner x q (n x) = 0 := orthogonal_unit_derivative g n hn (n x)
  have hwb : g.inner x (gradFun g w x) (gradFun g b x) =
      g.inner x (gradFun g b x) Y +
      mvfderiv I w x (ν x)*mvfderiv I b x (ν x) +
      mvfderiv I w x (n x)*mvfderiv I b x (n x) := by
    dsimp only [Y]
    rw [axial_mixed_projected_gradient_eq]
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [g.symm x (gradFun g b x) (gradFun g w x)]
    simp only [axial_mixed_gradient_pairing]
    ring
  have hwq : g.inner x (gradFun g w x) q = g.inner x q Y +
      mvfderiv I w x (ν x)*g.inner x (ν x) q := by
    dsimp only [Y]
    rw [axial_mixed_projected_gradient_eq]
    simp only [map_sub, map_smul, smul_eq_mul, hqn, mul_zero, sub_zero]
    rw [g.symm x q (gradFun g w x), g.symm x q (ν x)]
    ring
  have hc := axial_horizontal_mixed_cancellation_with_Z g ν n w b ζ x basis hON
    hν hn.self_of_nhds hνn hden hζ
  dsimp only at hc
  unfold axialMixedRayFirstOrder axialMixedRayResidual
  rw [axial_mixed_omega_gradient g w b om k x hw hω]
  change 4*g.inner x (gradFun g w x) (gradFun g b x) +
    g.inner x ((8*w x) • gradFun g w x-(k/w x) • axialMixedDefectGradient g w b x)
      (q-axialDivergence g n x • n x) = _
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
  rw [hwb, hwq, axial_mixed_gradient_pairing g w x (n x)]
  nlinarith only [hc]

end RicciFlow.VolumeDichotomy

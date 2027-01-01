/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationPairing
import RicciFlow.VolumeDichotomy.SignedBianchiGaussianWeak

/-! # Orientation-free compact Gaussian transfer of the actual div C0 test -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem mixed_tensor_first_add (x : M) (C : Tensor0SSpace 2 I x)
    (U V W : TangentSpace I x) : C ![U+V, W] = C ![U, W]+C ![V, W] := by
  have heq : ∀ Z : TangentSpace I x, Function.update ![0, W] (0 : Fin 2) Z = ![Z, W] := by
    intro Z; ext i; fin_cases i <;> simp
  simpa only [heq] using C.map_update_add ![0, W] (0 : Fin 2) U V

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem mixed_tensor_first_smul (x : M) (C : Tensor0SSpace 2 I x)
    (c : ℝ) (U V : TangentSpace I x) : C ![c • U, V] = c*C ![U, V] := by
  have heq : ∀ Z : TangentSpace I x, Function.update ![0, V] (0 : Fin 2) Z = ![Z, V] := by
    intro Z; ext i; fin_cases i <;> simp
  simpa only [heq, smul_eq_mul] using C.map_update_smul ![0, V] (0 : Fin 2) c U

/-- One Gaussian weak identity applies to any globally glued physical lower
block. Its true annihilation of grad f eliminates Gaussian differentiation,
so the identity requires no global orientation of the principal line. -/
theorem axial_mixed_global_lower_gaussian_testing
    (g : SmoothRiemannianMetric I M) (f m : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (C : Tensor0SField (I := I) (M := M) ∞ 2)
    (Z : SmoothTangentField (I := I) (M := M))
    (hm : HasCompactSupport (m : M → ℝ))
    (hCf : ∀ x, m x ≠ 0 → C x ![gradFun g f x, Z x] = 0) :
    let L := partialEval0SField (metricTensorField g) Z
    (∫ x, m x*gaussianWeight (f : M → ℝ) T x*covDiv0SField g C x ![Z x]
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -(∫ x, m x*gaussianWeight (f : M → ℝ) T x*
        inner0S g x 2 (metricNabla0S g L x) (C x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      ∫ x, gaussianWeight (f : M → ℝ) T x*C x ![gradFun g m x, Z x]
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  intro L
  let χ : C^∞⟮I, M; ℝ⟯ := m*gaussianSmoothWeight f T
  have hχ : HasCompactSupport (χ : M → ℝ) := hm.mul_right
  have h := integral_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport
    g 1 χ hχ L C
  have hp (x : M) : inner0S g x 2 (bianchiDifferentialTestTensor χ L x) (C x) =
      gaussianWeight (f : M → ℝ) T x*C x ![gradFun g m x, Z x] := by
    have ho (i j) : g.inner x (smoothOrthoFrameBasis g x i)
        (smoothOrthoFrameBasis g x j) = if i = j then 1 else 0 := by
      simpa only [smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j
    rw [bianchi_differential_test_pairing g χ Z x (smoothOrthoFrameBasis g x) ho]
    have hg := gradientFun_mul g (x := x) (m.contMDiff.mdifferentiableAt (by simp))
      ((gaussianSmoothWeight f T).contMDiff.mdifferentiableAt (by simp))
    change gradFun g χ x = m x • gradFun g (gaussianSmoothWeight f T) x +
      gaussianWeight (f : M → ℝ) T x • gradFun g m x at hg
    have hw := gradient_gaussianSmoothWeight g f T x
    change gradFun g (gaussianSmoothWeight f T) x =
      (-gaussianWeight (f : M → ℝ) T x*T⁻¹) • gradFun g f x at hw
    rw [hg, hw, mixed_tensor_first_add, mixed_tensor_first_smul, mixed_tensor_first_smul,
      mixed_tensor_first_smul]
    by_cases hmx : m x = 0
    · simp only [hmx, zero_mul, zero_add]
    · rw [hCf x hmx, mul_zero, mul_zero, zero_add]
  change (∫ x, χ x*inner0S g x 1 (covDiv0SField g C x) (L x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -(∫ x, χ x*inner0S g x 2 (metricNabla0S g L x) (C x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      ∫ x, inner0S g x 2 (bianchiDifferentialTestTensor χ L x) (C x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) at h
  simp_rw [hp] at h
  have hpair x : inner0S g x 1 (covDiv0SField g C x) (L x) =
      covDiv0SField g C x ![Z x] := axial_mixed_covector_lower_pairing g x _ Z
  simp_rw [hpair] at h
  exact h

end RicciFlow.VolumeDichotomy

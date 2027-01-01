/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPairing
import RicciFlow.VolumeDichotomy.SignedBianchiGaussian
import RicciFlow.VolumeDichotomy.LocalizedScalarFlux

/-! # Gaussian compact testing with exact radial cancellation -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem bianchi_first_slot_add (x : M) (A : Tensor0SSpace 2 I x)
    (U W V : TangentSpace I x) : A ![U + W,V] = A ![U,V] + A ![W,V] := by
  have hup (Z : TangentSpace I x) : Function.update ![0,V] (0 : Fin 2) Z = ![Z,V] := by
    ext i
    fin_cases i <;> simp
  simpa only [hup] using A.map_update_add ![0,V] (0 : Fin 2) U W

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem bianchi_first_slot_smul (x : M) (A : Tensor0SSpace 2 I x)
    (c : ℝ) (U V : TangentSpace I x) : A ![c • U,V] = c * A ![U,V] := by
  have hup (Z : TangentSpace I x) : Function.update ![0,V] (0 : Fin 2) Z = ![Z,V] := by
    ext i
    fin_cases i <;> simp
  simpa only [hup, smul_eq_mul] using A.map_update_smul ![0,V] (0 : Fin 2) c U

/-- Compact Gaussian weak testing of the actual C0. The true normal and
horizontality are required only where the compact scalar test is nonzero.
There is no derivative of C0 on the right and no Gaussian drift remainder. -/
theorem bianchi_centered_lower_gaussian_compact_testing
    (g : SmoothRiemannianMetric I M) (f a : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (ν n X : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (ha : HasCompactSupport (a : M → ℝ))
    (hgeom : ∀ x, a x ≠ 0 → 0 < normGradSqFun g f x ∧
      ν x = potentialUnitNormal g f x ∧ g.inner x (n x) (ν x) = 0) :
    let C := bianchiCenteredLowerTensor g ν n w b
    let L := partialEval0SField (metricTensorField g) X
    (∫ x, a x * gaussianWeight (f : M → ℝ) T x *
      inner0S g x 1 (covDiv0SField g C x) (L x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -(∫ x, a x * gaussianWeight (f : M → ℝ) T x *
        inner0S g x 2 (metricNabla0S g L x) (C x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      (∫ x, gaussianWeight (f : M → ℝ) T x * C x ![gradFun g a x,X x]
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
  let χ : C^∞⟮I, M; ℝ⟯ := a * gaussianSmoothWeight f T
  have hχ : HasCompactSupport (χ : M → ℝ) := ha.mul_right
  have hw := bianchi_centered_lower_compact_testing g ν n X w b χ hχ
  let C := bianchiCenteredLowerTensor g ν n w b
  let L := partialEval0SField (metricTensorField g) X
  have hp (x : M) : inner0S g x 2 (bianchiDifferentialTestTensor χ L x) (C x) =
      gaussianWeight (f : M → ℝ) T x * C x ![gradFun g a x,X x] := by
    have ho (i j) : g.inner x (smoothOrthoFrameBasis g x i)
        (smoothOrthoFrameBasis g x j) = if i = j then 1 else 0 := by
      simpa only [smoothOrthoFrameBasis_apply] using
        smoothOrthoFrame_orthonormal_at_center g x i j
    rw [bianchi_differential_test_pairing g χ X x (smoothOrthoFrameBasis g x) ho]
    have hg := gradientFun_mul g (x := x) (a.contMDiff.mdifferentiableAt (by simp))
      ((gaussianSmoothWeight f T).contMDiff.mdifferentiableAt (by simp))
    change gradFun g χ x = a x • gradFun g (gaussianSmoothWeight f T) x +
      gaussianWeight (f : M → ℝ) T x • gradFun g a x at hg
    have hgw := gradient_gaussianSmoothWeight g f T x
    change gradFun g (gaussianSmoothWeight f T) x =
      (-gaussianWeight (f : M → ℝ) T x * T⁻¹) • gradFun g f x at hgw
    rw [hg, hgw, bianchi_first_slot_add,
      bianchi_first_slot_smul, bianchi_first_slot_smul, bianchi_first_slot_smul]
    by_cases hax : a x = 0
    · simp only [hax, zero_mul, zero_add]
    · obtain ⟨hpx,hν,hh⟩ := hgeom x hax
      have hu : g.inner x (ν x) (ν x) = 1 := by
        rw [hν]
        exact potentialUnitNormal_unit g f x hpx
      have hz : C x ![gradFun g f x,X x] = 0 :=
        bianchiCenteredLowerTensor_potential_first g f ν n w b x hpx hν hu hh (X x)
      rw [hz, mul_zero, mul_zero, zero_add]
  change (∫ x, χ x * inner0S g x 1 (covDiv0SField g C x) (L x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
    -(∫ x, χ x * inner0S g x 2 (metricNabla0S g L x) (C x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
    (∫ x, inner0S g x 2 (bianchiDifferentialTestTensor χ L x) (C x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) at hw
  simp_rw [hp] at hw
  exact hw

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGaussian

/-! # Compact Gaussian testing of the axial Yano identity

This is the exact weak identity underlying `eq:signed-ray` in
`VolumeDichotomy02.tex`; replacing Ric(n,n) by b and estimating its potential
normal errors are separate geometric steps.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem axial_gaussian_boundary_integrable
    (g : SmoothRiemannianMetric I M) (f ψ : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (X : SmoothTangentField (I := I) (M := M))
    (hψ : HasCompactSupport (ψ : M → ℝ)) :
    Integrable (fun y => g.inner y (gradFun g ψ y) (X y) *
      gaussianWeight (f : M → ℝ) T y) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let P : SmoothTangentField (I := I) (M := M) :=
    ⟨gradFun g ψ, gradFun_contMDiff_total g ψ.contMDiff⟩
  have hc : Continuous (fun y => g.inner y (gradFun g ψ y) (X y) *
      gaussianWeight (f : M → ℝ) T y) :=
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g P X).continuous.mul
      (gaussianSmoothWeight f T).contMDiff.continuous
  have hs : Function.support (fun y => g.inner y (gradFun g ψ y) (X y) *
      gaussianWeight (f : M → ℝ) T y) ⊆ tsupport (ψ : M → ℝ) := by
    intro y hy
    apply support_gradFun_subset g (ψ : M → ℝ)
    intro hz
    apply hy
    change gradFun g ψ y = 0 at hz
    change g.inner y (gradFun g ψ y) (X y) * gaussianWeight (f : M → ℝ) T y = 0
    rw [hz]
    simp only [map_zero, _root_.zero_apply, zero_mul]
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hc
    (HasCompactSupport.of_support_subset_isCompact hψ hs)

/-- The compact Gaussian weak Yano density has integral zero. Every term
containing a derivative of the axial field remains inside one integrable
density; compactness supplies all boundary integrability automatically. -/
theorem integral_compact_axial_yano_density [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (f ψ : C^∞⟮I, M; ℝ⟯)
    (n : SmoothTangentField (I := I) (M := M)) (T : ℝ)
    (hψ : HasCompactSupport (ψ : M → ℝ)) :
    let density := fun x =>
      (ψ x * (ricciTensor g x (n x) (n x) +
        LinearMap.trace ℝ (TangentSpace I x)
          ((metricCov g (fun y => n y) x).toLinearMap *
            (metricCov g (fun y => n y) x).toLinearMap) -
        (axialDivergence g n x) ^ 2 - T⁻¹ *
          g.inner x (gradFun g f x) (axialYanoFlux g n x)) +
      g.inner x (gradFun g ψ x) (axialYanoFlux g n x)) *
        gaussianWeight (f : M → ℝ) T x
    Integrable density (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, density x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
  intro density
  have hb := axial_gaussian_boundary_integrable g f ψ T (axialYanoFlux g n) hψ
  obtain ⟨hi, he⟩ := integral_cutoff_gaussianWeightedDivergence g f ψ T
    (axialYanoFlux g n) hψ hb
  have hd (x : M) : density x =
      ψ x * gaussianWeightedDivergence g f T (axialYanoFlux g n) x *
        gaussianWeight (f : M → ℝ) T x +
      g.inner x (gradFun g ψ x) (axialYanoFlux g n x) *
        gaussianWeight (f : M → ℝ) T x := by
    rw [axialYanoFlux_gaussianWeightedDivergence g f n T x]
    dsimp only [density]
    have hflux : axialYanoFlux g n x = projectedEvolutionFieldDerivative g n n x -
        axialDivergence g n x • n x := rfl
    rw [hflux]
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  have hfun : density = (fun x =>
      ψ x * gaussianWeightedDivergence g f T (axialYanoFlux g n) x *
        gaussianWeight (f : M → ℝ) T x +
      g.inner x (gradFun g ψ x) (axialYanoFlux g n x) *
        gaussianWeight (f : M → ℝ) T x) := funext hd
  rw [hfun]
  have he' : (∫ x, ψ x * gaussianWeightedDivergence g f T (axialYanoFlux g n) x *
      gaussianWeight (f : M → ℝ) T x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -(∫ x, g.inner x (gradFun g ψ x) (axialYanoFlux g n x) *
        gaussianWeight (f : M → ℝ) T x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
    have hgrad : gradientFun g (ψ : M → ℝ) = gradFun g (ψ : M → ℝ) := by
      funext y
      unfold gradientFun gradFun mvfderiv
      rfl
    simpa only [hgrad] using he
  exact ⟨hi.add hb, by rw [integral_add hi hb, he', neg_add_cancel]⟩

end RicciFlow.VolumeDichotomy

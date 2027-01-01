/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.LocalizedScalarFlux
import RicciFlow.VolumeDichotomy.ScalarTailExhaustion

/-! # Compact outer testing of the genuine scalar switch flux -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem scalar_switch_boundary_integrable
    (g : SmoothRiemannianMetric I M) (f ξ : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hξ : HasCompactSupport (ξ : M → ℝ)) :
    Integrable (fun x => g.inner x (gradientFun g ξ x) (X x) *
      gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hc : Continuous (fun x => g.inner x (gradientFun g ξ x) (X x) *
      gaussianWeight (f : M → ℝ) T x) := by
    change Continuous (fun x => g.inner x (gradG g ξ x) (X x) *
      gaussianWeight (f : M → ℝ) T x)
    exact (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g
      (gradG g ξ) X).continuous.mul
      (gaussianSmoothWeight f T).contMDiff.continuous
  have hs : Function.support (fun x => g.inner x (gradientFun g ξ x) (X x) *
      gaussianWeight (f : M → ℝ) T x) ⊆ tsupport (ξ : M → ℝ) := by
    intro x hx
    apply support_gradFun_subset g (ξ : M → ℝ)
    intro hz
    apply hx
    change gradFun g ξ x = 0 at hz
    change g.inner x (gradFun g ξ x) (X x) * gaussianWeight (f : M → ℝ) T x = 0
    rw [hz]
    simp only [map_zero,_root_.zero_apply,zero_mul]
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hc
    (HasCompactSupport.of_support_subset_isCompact hξ hs)

/-- The scalar switch identity with the true compact outer boundary term.
The variable weight W is arbitrary smooth and may have noncompact support. -/
theorem integral_scalar_switch_compact_test
    (g : SmoothRiemannianMetric I M) (f W ξ : C^∞⟮I, M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (T : ℝ)
    (hξ : HasCompactSupport (ξ : M → ℝ)) :
    let b : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun x => h (metricScalarAt g x),hh.contMDiff.comp (metricScalar_smooth g)⟩
    let D := fun x => h (metricScalarAt g x) * calibrationOperator g f W x + W x *
      (deriv h (metricScalarAt g x) * scalarWeightH g f T x +
        deriv (deriv h) (metricScalarAt g x) * normGradSqFun g (metricScalarAt g) x)
    let B := fun x => W x * deriv h (metricScalarAt g x) *
      g.inner x (gradientFun g ξ x) (gradientFun g (metricScalarAt g) x)
    Integrable (fun x => ξ x * D x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    Integrable (fun x => B x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    (∫ x, ξ x * calibrationOperator g f (b * W) x * gaussianWeight (f : M → ℝ) T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      (∫ x, ξ x * D x * gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      2 * ∫ x, B x * gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  intro b D B
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  let d : C^∞⟮I, M; ℝ⟯ := ⟨fun x => deriv h (S x),
    (contDiff_infty_iff_deriv.mp hh).2.contMDiff.comp S.contMDiff⟩
  let X := smoothSmul ((W * d : C^∞⟮I, M; ℝ⟯) : M → ℝ)
    (W * d).contMDiff (gradG g S)
  have hBx (x : M) : g.inner x (gradientFun g ξ x) (X x) = B x := by
    change g.inner x (gradientFun g ξ x)
      ((W x * deriv h (metricScalarAt g x)) • gradientFun g (metricScalarAt g) x) = _
    rw [map_smul]
    rfl
  have hB := scalar_switch_boundary_integrable g f ξ T X hξ
  simp only [hBx] at hB
  obtain ⟨hi,he⟩ := integral_cutoff_gaussianWeightedDivergence g f ξ T X hξ
    (scalar_switch_boundary_integrable g f ξ T X hξ)
  simp only [hBx] at he
  have hQcont : ContMDiff I 𝓘(ℝ) ∞ (calibrationOperator g f (b * W)) :=
    ((contMDiff_const.sub (metricScalar_smooth g)).mul (b * W).contMDiff).sub
      (weightedLaplacian_contMDiff g f (b * W))
  have hQ := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    ((ξ.contMDiff.continuous.mul hQcont.continuous).mul
      (gaussianSmoothWeight f T).contMDiff.continuous) (hξ.mul_right.mul_right)
  change Integrable (fun x => ξ x * calibrationOperator g f (b * W) x *
    gaussianWeight (f : M → ℝ) T x)
    (riemannianVolumeMeasure (I := I) (M := M) g) at hQ
  have hp (x : M) : ξ x * D x * gaussianWeight (f : M → ℝ) T x =
      ξ x * calibrationOperator g f (b * W) x * gaussianWeight (f : M → ℝ) T x +
        2 * (ξ x * gaussianWeightedDivergence g f T X x *
          gaussianWeight (f : M → ℝ) T x) := by
    have hhx := calibrationOperator_smooth_comp_product_eq_divergence g f W S h hh T x
    change calibrationOperator g f (b * W) x - D x =
      -2 * gaussianWeightedDivergence g f T X x at hhx
    linear_combination -ξ x * gaussianWeight (f : M → ℝ) T x * hhx
  have hD := (hQ.add (hi.const_mul 2)).congr (Eventually.of_forall fun x => (hp x).symm)
  refine ⟨hD,hB,?_⟩
  have hd : (∫ x, ξ x * D x * gaussianWeight (f : M → ℝ) T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      (∫ x, ξ x * calibrationOperator g f (b * W) x * gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
        2 * ∫ x, B x * gaussianWeight (f : M → ℝ) T x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    simp_rw [hp]
    rw [integral_add hQ (hi.const_mul 2),integral_const_mul,he]
    ring
  linarith only [hd]

end RicciFlow.VolumeDichotomy

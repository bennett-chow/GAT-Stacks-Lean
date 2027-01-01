import IndexTheory.Analysis.SmoothFormAlternatingL2
import IndexTheory.Integration.MetricFormL2Pairing
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr

/-! # Normalization of the smooth-form inclusion in tensor L² -/
noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
private theorem smoothFormToTensor_inner_pointwise {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M k) (x : M) :
    tensorInnerPointwise g 0 k x ((smoothFormToTensor g α).toFun x)
      ((smoothFormToTensor g β).toFun x) =
      (k.factorial : ℝ) * metricExteriorInnerAt g x (α x) (β x) := by
  have heval (γ : DifferentialForm I M k) :
      (smoothFormToTensor g γ).toSection x (unitZeroSec (I := I) (M := M) x) =
        (γ x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (γ x) v = (γ x) v
    change (1 : ℝ) • (γ x) v = (γ x) v
    exact one_smul _ _
  rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
    tensorInnerPointwise_eq_inner0S, heval, heval]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x k b
    (metricInverseInBasis_of_orthonormal g b hb)]
  exact (factorial_mul_metricExteriorInnerAt g x b hb (α x) (β x)).symm

/-- The tensor L² pairing of smooth forms equals the canonical exterior pairing
multiplied by the degree factorial. -/
theorem smoothFormToTensor_inner {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M k) :
    ⟪(smoothFormToTensor g α : TensorL2 0 k g),
      (smoothFormToTensor g β : TensorL2 0 k g)⟫_ℝ =
      (k.factorial : ℝ) * metricFormL2Inner g α β := by
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  unfold tensorL2Inner metricFormL2Inner
  simp_rw [smoothFormToTensor_inner_pointwise]
  exact integral_const_mul _ _

/-- The alternating range retains the same tensor normalization in every degree. -/
theorem smoothFormToAlternatingL2_inner {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M k) :
    ⟪smoothFormToAlternatingL2 g k α, smoothFormToAlternatingL2 g k β⟫_ℝ =
      (k.factorial : ℝ) * metricFormL2Inner g α β :=
  smoothFormToTensor_inner g α β

/-- No nonzero smooth form is lost in its actual alternating L² realization. -/
theorem smoothFormToAlternatingL2_injective
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.Injective (smoothFormToAlternatingL2 g k) := by
  intro α β h
  have hzero : smoothFormToAlternatingL2 g k (α - β) = 0 := by
    rw [map_sub, h, sub_self]
  have hn := smoothFormToAlternatingL2_inner g (α - β) (α - β)
  rw [hzero, inner_zero_left] at hn
  have hfactor : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have he := (mul_eq_zero.mp hn.symm).resolve_left hfactor
  exact sub_eq_zero.mp ((metricFormL2Inner_self_eq_zero g (α - β)).mp he)

end IndexTheory.Analysis

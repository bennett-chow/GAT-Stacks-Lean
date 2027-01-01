import IndexTheory.Analysis.TwoFormHeatPointwiseBounds
import IndexTheory.Analysis.TwoFormHeatKernelTimeRegularity

/-! # Polynomial small-time Sobolev bounds for actual heat-kernel columns -/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis

private theorem metric_abs_inner_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (v w : V) :
    |D.inner v w| ≤ Real.sqrt (D.inner v v) * Real.sqrt (D.inner w w) := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_linearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (u : V) : Real.sqrt (D.inner u u) = ‖e u‖ := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hn, hn, ← he, MetricFiberData.ofInnerProductSpace_inner]
  exact abs_real_inner_le_norm _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_fiber_form (α : DifferentialForm I M 2) (x : M) :
    riemannianFiberNormSq g 0 2 x ((smoothFormToTensor g α).toSection x) =
      (twoFormMetricData g x).inner (α x) (α x) := by
  have hu : MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := rfl
  have heval : (smoothFormToTensor g α).toSection x
      (unitZeroSec (I := I) (M := M) x) = (α x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (α x) v = (α x) v
    rw [hu, one_smul]
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, tensorInnerPointwise_eq_inner0S,
    twoFormMetricData_inner, heval]
  rfl

/-- The adjoint of two-form heat evaluation has a uniform small-time bound in the actual
fiber metric. -/
theorem exists_twoFormHeatEvaluationAdjoint_smallTime_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ (y : M)
      (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
      ‖twoFormHeatEvaluationAdjoint g o t ht y v‖ ≤
        (C / t ^ 2) * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_twoFormHeat_smallTime_fiberNormSq_bound g o
  refine ⟨C, hC, fun t ht ht1 y v => ?_⟩
  let f := twoFormHeatEvaluationAdjoint g o t ht y v
  let D := twoFormMetricData g y
  have hinner : ‖f‖ ^ 2 = D.inner v (twoFormHeatEvaluation g o t ht y f) := by
    rw [← real_inner_self_eq_norm_sq]
    exact twoFormHeatEvaluationAdjoint_inner g o t ht y v f
  have hE : Real.sqrt (D.inner (twoFormHeatEvaluation g o t ht y f)
      (twoFormHeatEvaluation g o t ht y f)) ≤ (C / t ^ 2) * ‖f‖ := by
    have h := hbound t ht ht1 f y
    rw [tensor_fiber_form] at h
    rw [← mul_pow] at h
    exact (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq (by positivity)).le
  have hsq : ‖f‖ * ‖f‖ ≤ ((C / t ^ 2) * Real.sqrt (D.inner v v)) * ‖f‖ := by
    calc
      _ = D.inner v (twoFormHeatEvaluation g o t ht y f) := by rw [← hinner, sq]
      _ ≤ |D.inner v (twoFormHeatEvaluation g o t ht y f)| := le_abs_self _
      _ ≤ Real.sqrt (D.inner v v) * Real.sqrt (D.inner
          (twoFormHeatEvaluation g o t ht y f) (twoFormHeatEvaluation g o t ht y f)) :=
        metric_abs_inner_le D v _
      _ ≤ Real.sqrt (D.inner v v) * ((C / t ^ 2) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)
      _ = _ := by ring
  by_cases h0 : ‖f‖ = 0
  · change ‖f‖ ≤ _
    rw [h0]
    positivity
  · exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- Every even Sobolev norm of the actual two-form heat-kernel column admits a
polynomial bound uniform in the input point and input covector. -/
theorem exists_twoFormHeatKernelColumn_sobolev_smallTime_bound (n : ℕ) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ (y : M)
      (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
      ‖ccTensorToHs g 2 ((2 * n : ℕ) : ℝ)
        (smoothFormToTensor g (twoFormHeatKernelColumn g o t ht y v))‖ ≤
        (C / t ^ (n + 2)) * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hheat⟩ := exists_twoFormHeatSemigroup_sobolev_bound g o n
  obtain ⟨C₁, hC₁, hadj⟩ := exists_twoFormHeatEvaluationAdjoint_smallTime_bound g o
  refine ⟨C₀ * C₁ * (2 : ℝ) ^ (n + 2), by positivity, fun t ht ht1 y v => ?_⟩
  have hhalf : t / 2 ≤ 1 := by linarith
  let f := twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y v
  obtain ⟨u, hu, hb⟩ := hheat (t / 2) (half_pos ht) hhalf f
  have he : ccTensorToHs g 2 ((2 * n : ℕ) : ℝ)
      (smoothFormToTensor g (twoFormHeatKernelColumn g o t ht y v)) = u := by
    apply tensorHsToL2_injective (by positivity)
    rw [tensorHsToL2_ccTensorToHs, hu]
    exact congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL2 g o (t / 2) (half_pos ht) f)
  rw [he]
  calc
    _ ≤ (C₀ / (t / 2) ^ n) * ‖f‖ := hb
    _ ≤ (C₀ / (t / 2) ^ n) *
        ((C₁ / (t / 2) ^ 2) * Real.sqrt ((twoFormMetricData g y).inner v v)) :=
      mul_le_mul_of_nonneg_left (hadj (t / 2) (half_pos ht) hhalf y v) (by positivity)
    _ = _ := by rw [div_pow, div_pow, pow_add, pow_add]; field_simp

end IndexTheory.Analysis

import IndexTheory.Analysis.TwoFormHeatEvaluation
import IndexTheory.Analysis.TwoFormHeatSemigroupPositivity
import IndexTheory.Analysis.SmoothFormL2Pairing
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The canonical two-form heat kernel from bounded evaluation -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The adjoint of heat evaluation for the actual tensor fiber metric and
its matching completed tensor L² inner product. -/
def twoFormHeatEvaluationAdjoint (t : ℝ) (ht : 0 < t) (x : M) :
    (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (tensorL2AlternatingProjection g 2).range :=
  let X := (tensorL2AlternatingProjection g 2).range
  let F := TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  let A : X →L[ℝ] F := twoFormHeatEvaluation g o t ht x
  let B : F →ₗ[ℝ] (X →L[ℝ] ℝ) :=
    { toFun v := ((twoFormMetricData g x).innerCLM v).comp A
      map_add' v w := by
        ext f
        change (twoFormMetricData g x).inner (v + w) (A f) =
          (twoFormMetricData g x).inner v (A f) + (twoFormMetricData g x).inner w (A f)
        simp only [MetricFiberData.inner, map_add, LinearMap.add_apply]
      map_smul' c v := by
        ext f
        change (twoFormMetricData g x).inner (c • v) (A f) =
          c * (twoFormMetricData g x).inner v (A f)
        simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul] }
  ((InnerProductSpace.toDual ℝ X).symm.toLinearEquiv.toLinearMap.comp B).toContinuousLinearMap

/-- The defining adjoint identity uses the actual metric at the evaluated point. -/
theorem twoFormHeatEvaluationAdjoint_inner (t : ℝ) (ht : 0 < t) (x : M)
    (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (f : (tensorL2AlternatingProjection g 2).range) :
    ⟪twoFormHeatEvaluationAdjoint g o t ht x v, f⟫_ℝ =
      (twoFormMetricData g x).inner v (twoFormHeatEvaluation g o t ht x f) := by
  unfold twoFormHeatEvaluationAdjoint
  change ⟪(InnerProductSpace.toDual ℝ (tensorL2AlternatingProjection g 2).range).symm
    (((twoFormMetricData g x).innerCLM v).comp (twoFormHeatEvaluation g o t ht x)), f⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- The heat kernel acts between the actual two-form fibers. The adjoint and
L² space both use the tensor metric, twice the exterior metric. -/
def twoFormHeatKernel (t : ℝ) (ht : 0 < t) (x y : M) :
    (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (twoFormHeatEvaluation g o (t / 2) (half_pos ht) x).comp
    (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y)

/-- Pairing the heat kernel is the Hilbert pairing of its two evaluation adjoints. -/
theorem twoFormHeatKernel_inner (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner (twoFormHeatKernel g o t ht x y v) w =
      ⟪twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y v,
        twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w⟫_ℝ := by
  rw [(twoFormMetricData g x).inner_comm, real_inner_comm,
    twoFormHeatEvaluationAdjoint_inner]
  rfl

/-- Swapping the two points gives the fiber-metric adjoint of the heat kernel. -/
theorem twoFormHeatKernel_adjoint (t : ℝ) (ht : 0 < t) (x y : M) :
    MetricFiberData.adjoint (twoFormMetricData g y) (twoFormMetricData g x)
      (twoFormHeatKernel g o t ht x y).toLinearMap =
        (twoFormHeatKernel g o t ht y x).toLinearMap := by
  apply LinearMap.ext
  intro w
  apply (twoFormMetricData g y).flat.injective
  ext v
  change (twoFormMetricData g y).inner _ v = (twoFormMetricData g y).inner _ v
  rw [MetricFiberData.adjoint_inner, (twoFormMetricData g x).inner_comm]
  change (twoFormMetricData g x).inner (twoFormHeatKernel g o t ht x y v) w =
    (twoFormMetricData g y).inner (twoFormHeatKernel g o t ht y x w) v
  rw [twoFormHeatKernel_inner, twoFormHeatKernel_inner, real_inner_comm]

/-- The diagonal heat kernel is positive for the actual fiber metric. -/
theorem twoFormHeatKernel_inner_self_nonneg (t : ℝ) (ht : 0 < t) (x : M)
    (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    0 ≤ (twoFormMetricData g x).inner (twoFormHeatKernel g o t ht x x v) v := by
  rw [twoFormHeatKernel_inner]
  exact real_inner_self_nonneg

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem fiber_inner_eq_two_exterior (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

private theorem kernel_row_pair (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner w (twoFormHeatKernel g o t ht x y v) =
      (twoFormMetricData g y).inner v
        ((smoothTwoFormHeatSemigroup g o (t / 2) (half_pos ht)
          (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)) y) := by
  rw [(twoFormMetricData g x).inner_comm, twoFormHeatKernel_inner,
    twoFormHeatEvaluationAdjoint_inner, twoFormHeatEvaluation_apply]

omit [I.Boundaryless] in
private theorem smooth_inner_integral (α β : DifferentialForm I M 2) :
    ⟪smoothFormToAlternatingL2 g 2 α, smoothFormToAlternatingL2 g 2 β⟫_ℝ =
      ∫ y, (twoFormMetricData g y).inner (α y) (β y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  rw [smoothFormToAlternatingL2_inner]
  simp_rw [fiber_inner_eq_two_exterior]
  change 2 * (∫ y, metricExteriorInnerAt g y (α y) (β y)
    ∂riemannianVolumeMeasure (I := I) (M := M) g) = _
  exact (integral_const_mul _ _).symm

private theorem continuous_kernel_apply (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 2) :
    Continuous (fun y => twoFormHeatKernel g o t ht x y (α y)) := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
  let D := twoFormMetricData g x
  have hc (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
      Continuous (fun y => D.inner w (twoFormHeatKernel g o t ht x y (α y))) := by
    simp_rw [D, kernel_row_pair, fiber_inner_eq_two_exterior]
    exact continuous_const.mul (contMDiff_metricExteriorInnerAt g α _).continuous
  have he : (fun y => twoFormHeatKernel g o t ht x y (α y)) =
      fun y => ∑ i, D.inner (D.flat.symm (b.coord i))
        (twoFormHeatKernel g o t ht x y (α y)) • b i := by
    funext y
    simpa only [MetricFiberData.inner, LinearEquiv.apply_symm_apply, Module.Basis.coord_apply]
      using (b.sum_repr (twoFormHeatKernel g o t ht x y (α y))).symm
  rw [he]
  exact continuous_finsetSum _ (fun i _ => (hc _).smul continuous_const)

/-- Every smooth input gives an integrable section of the fixed output fiber. -/
theorem integrable_twoFormHeatKernel_apply (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 2) :
    Integrable (fun y => twoFormHeatKernel g o t ht x y (α y))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simpa using (continuous_kernel_apply g o t ht x α).continuousOn.integrableOn_compact
    isCompact_univ

private theorem kernel_integral_pair (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 2) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (∫ y, (twoFormMetricData g x).inner w (twoFormHeatKernel g o t ht x y (α y))
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    (twoFormMetricData g x).inner w
      ((smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 α)) x) := by
  simp_rw [kernel_row_pair]
  rw [← smooth_inner_integral, smoothTwoFormHeatSemigroup_toL2]
  have hs := (twoFormHeatSemigroup_isSelfAdjoint g o (half_pos ht).le).isSymmetric
    (smoothFormToAlternatingL2 g 2 α)
    (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)
  change ⟪twoFormHeatSemigroup g o (t / 2) (smoothFormToAlternatingL2 g 2 α),
      twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w⟫_ℝ =
    ⟪smoothFormToAlternatingL2 g 2 α, twoFormHeatSemigroup g o (t / 2)
      (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)⟫_ℝ at hs
  rw [← hs, real_inner_comm, twoFormHeatEvaluationAdjoint_inner, twoFormHeatEvaluation_apply]
  have h := smoothTwoFormHeatSemigroup_apply_add g o (t / 2) (t / 2)
    (half_pos ht) (half_pos ht).le (smoothFormToAlternatingL2 g 2 α)
  have he : t / 2 + t / 2 = t := by ring
  simpa only [he] using (congrArg (fun β : DifferentialForm I M 2 =>
    (twoFormMetricData g x).inner w (β x)) h).symm

/-- Integrating the canonical kernel recovers the actual smooth heat output. -/
theorem twoFormHeatKernel_integral (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 2) :
    (∫ y, twoFormHeatKernel g o t ht x y (α y)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
        (smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 α)) x := by
  apply (twoFormMetricData g x).flat.injective
  ext w
  change (twoFormMetricData g x).inner _ w = (twoFormMetricData g x).inner _ w
  rw [(twoFormMetricData g x).inner_comm _ w, (twoFormMetricData g x).inner_comm _ w]
  calc
    _ = ∫ y, (twoFormMetricData g x).inner w (twoFormHeatKernel g o t ht x y (α y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      (((twoFormMetricData g x).innerCLM w).integral_comp_comm
        (integrable_twoFormHeatKernel_apply g o t ht x α)).symm
    _ = _ := kernel_integral_pair g o t ht x α w

end IndexTheory.Analysis

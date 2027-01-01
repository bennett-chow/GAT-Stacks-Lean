import IndexTheory.Analysis.OneFormHeatSummability
import IndexTheory.Analysis.HilbertBasisDiagonalOperator
import IndexTheory.Analysis.SmoothFormL2Pairing
import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Endomorphism
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach
import IndexTheory.Geometry.HodgeLaplacianOneForm4

/-!
# The heat kernel of the one-form Hodge Laplacian

The fiber metric on one-covectors as metric fiber data; pointwise evaluation of the smooth
heat flow `e^{-tΔ₁}`; the heat kernel `K_t(x,y) : Λ¹_y →L Λ¹_x` with its symmetry, positivity,
integral (column) representation and spectral expansion over the smooth eigenbasis; time
regularity, the semigroup convolution identity, exponential decay and compactness.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory
open Analysis


section OneFormFiberMetric
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private local instance oneFormFiberFiniteDimensional_fmd (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- The covariant one-tensor underlying a one-covector, as a linear map. -/
def oneFormTensorLinearAt {x : M} :
    (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) →ₗ[ℝ] Tensor0SSpace 1 I x where
  toFun a := a.toContinuousMultilinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The musical map of the tensor fiber metric on one-covectors. -/
def oneFormFlatLinearAt (g : SmoothRiemannianMetric I M) (x : M) :
    (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) →ₗ[ℝ]
      Module.Dual ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (oneFormTensorLinearAt (I := I) (x := x)).dualMap.comp
    ((flat0S (I := I) g x 1).toLinearMap.comp (oneFormTensorLinearAt (I := I) (x := x)))

theorem oneFormFlatLinearAt_apply (g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormFlatLinearAt (I := I) g x a b =
      inner0S (I := I) g x 1 a.toContinuousMultilinearMap b.toContinuousMultilinearMap :=
  rfl

theorem oneFormFlatLinearAt_injective (g : SmoothRiemannianMetric I M) (x : M) :
    Function.Injective (oneFormFlatLinearAt (I := I) g x) := by
  intro a b hab
  have hzero : inner0S (I := I) g x 1 (a - b).toContinuousMultilinearMap
      (a - b).toContinuousMultilinearMap = 0 := by
    have hflat : oneFormFlatLinearAt (I := I) g x (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    have happly := congrArg
      (fun f : Module.Dual ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) => f (a - b)) hflat
    simpa only [oneFormFlatLinearAt_apply, LinearMap.zero_apply] using happly
  have htensor : (a - b).toContinuousMultilinearMap = 0 :=
    ((tensor0SMetricData (I := I) g x 1).inner_self_eq_zero_iff _).mp hzero
  have hform : a - b = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    exact congrArg (fun T : Tensor0SSpace 1 I x => T v) htensor
  exact sub_eq_zero.mp hform

/-- The tensor fiber metric on one-covectors, packaged as metric fiber data. -/
def oneFormMetricData (g : SmoothRiemannianMetric I M) (x : M) :
    MetricFiberData (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  MetricFiberData.ofFlat (oneFormFlatLinearAt (I := I) g x)
    (oneFormFlatLinearAt_injective (I := I) g x)
    (fun a b => by
      rw [oneFormFlatLinearAt_apply, oneFormFlatLinearAt_apply]
      exact inner0S_symm (I := I) g x _ _)
    (fun a => (tensor0SMetricData (I := I) g x 1).inner_nonneg _)

@[simp] theorem oneFormMetricData_inner (g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData (I := I) g x).inner a b =
      inner0S (I := I) g x 1 a.toContinuousMultilinearMap b.toContinuousMultilinearMap :=
  rfl

end OneFormFiberMetric


section PortOneFormHeatSemigroupPositivity
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- At nonnegative time the actual spectral one-form heat operator is self-adjoint. -/
theorem oneFormHeatSemigroup_isSelfAdjoint
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t) : IsSelfAdjoint (oneFormHeatSemigroup g o t) := by
  exact (oneFormCurvatureShiftedResolventEigenbasis g).isSelfAdjoint_of_repr_apply
    (oneFormHeatSemigroup g o t)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t))
    (fun f i => oneFormHeatSemigroup_repr_apply g o ht f i)

/-- The actual one-form heat operator has a nonnegative quadratic form. -/
theorem oneFormHeatSemigroup_inner_nonneg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t) (f : (tensorL2AlternatingProjection g 1).range) :
    0 ≤ ⟪f, oneFormHeatSemigroup g o t f⟫ := by
  exact (oneFormCurvatureShiftedResolventEigenbasis g).inner_nonneg_of_repr_apply
    (oneFormHeatSemigroup g o t)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t))
    (fun u i => oneFormHeatSemigroup_repr_apply g o ht u i)
    (fun _ => (Real.exp_pos _).le) f

/-- No nonzero alternating L² form is annihilated in finite nonnegative heat time. -/
theorem oneFormHeatSemigroup_injective
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t) : Function.Injective (oneFormHeatSemigroup g o t) := by
  exact (oneFormCurvatureShiftedResolventEigenbasis g).injective_of_repr_apply
    (oneFormHeatSemigroup g o t)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t))
    (fun f i => oneFormHeatSemigroup_repr_apply g o ht f i)
    (fun _ => ne_of_gt (Real.exp_pos _))

end PortOneFormHeatSemigroupPositivity


section PortOneFormHeatEvaluation
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
variable [NeZero (Module.finrank ℝ E)]

private def heatSobolevLinear_K1TwoFormHeatEvaluation (σ t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 1).range →ₗ[ℝ] TensorHs g 0 1 σ :=
  (ccToHsLin g 1 σ).comp ((smoothFormToTensor g).comp (smoothOneFormHeatSemigroup g o t ht))

private theorem heatSobolevLinear_toL2_K1TwoFormHeatEvaluation {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 1).range) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1) hσ
        (heatSobolevLinear_K1TwoFormHeatEvaluation g o σ t ht f) =
      (oneFormHeatSemigroup g o t f : TensorL2 0 1 g) := by
  change tensorHsToL2 _ hσ
    (ccTensorToHs g 1 σ (smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f))) = _
  rw [tensorHsToL2_ccTensorToHs]
  exact congrArg Subtype.val (smoothOneFormHeatSemigroup_toL2 g o t ht f)

private theorem heatSobolevLinear_continuous_K1TwoFormHeatEvaluation {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    Continuous (heatSobolevLinear_K1TwoFormHeatEvaluation g o σ t ht) := by
  let hc := tensorResolventL2_isCompactOperator g 0 1
  let J := tensorHsToL2 hc hσ
  apply (heatSobolevLinear_K1TwoFormHeatEvaluation g o σ t ht).continuous_of_seq_closed_graph
  intro u x y hux huy
  apply tensorHsToL2_injective hσ
  have hy := (J.continuous.tendsto y).comp huy
  have hy' : Filter.Tendsto
      (fun n => (oneFormHeatSemigroup g o t (u n) : TensorL2 0 1 g))
      Filter.atTop (nhds (J y)) := by
    change Filter.Tendsto (fun n => J (heatSobolevLinear_K1TwoFormHeatEvaluation g o σ t ht (u n)))
      Filter.atTop (nhds (J y)) at hy
    simpa only [J, heatSobolevLinear_toL2_K1TwoFormHeatEvaluation] using hy
  have hx := (((tensorL2AlternatingProjection g 1).range.subtypeL.comp
    (oneFormHeatSemigroup g o t)).continuous.tendsto x).comp hux
  exact (tendsto_nhds_unique hy' hx).trans (heatSobolevLinear_toL2_K1TwoFormHeatEvaluation g o hσ t ht x).symm

private def heatSobolevCLM_K1TwoFormHeatEvaluation (σ : ℝ) (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 1).range →L[ℝ] TensorHs g 0 1 σ :=
  ⟨heatSobolevLinear_K1TwoFormHeatEvaluation g o σ t ht, heatSobolevLinear_continuous_K1TwoFormHeatEvaluation g o hσ t ht⟩

private theorem heat_tensor_uniform_bound_K1TwoFormHeatEvaluation (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 1).range) (x : M),
      riemannianFiberNormSq g 0 1 x
        ((smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f)).toSection x) ≤
          C ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 1
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g 1 3
  let A := heatSobolevCLM_K1TwoFormHeatEvaluation g o 3 (by norm_num) t ht
  refine ⟨C₀ * C₁ * ‖A‖, by positivity, fun f x => ?_⟩
  let S := smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f)
  have hp := hpoint S x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 1 j S‖) ≤
      C₁ * (‖A‖ * ‖f‖) := by
    exact (hjet S).trans (mul_le_mul_of_nonneg_left (A.le_opNorm f) hC₁)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 1 j S‖ ^ 2) ≤
      (C₁ * (‖A‖ * ‖f‖)) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * (‖A‖ * ‖f‖)) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = _ := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private theorem form_tensor_unit_K1TwoFormHeatEvaluation (α : DifferentialForm I M 1) (x : M) :
    (smoothFormToTensor g α).toSection x (unitZeroSec (I := I) (M := M) x) =
      (α x).toContinuousMultilinearMap := by
  ext v
  change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
    (unitZeroSec (I := I) (M := M) x)) • (α x) v = (α x) v
  change (1 : ℝ) • (α x) v = (α x) v
  exact one_smul _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private theorem form_tensor_fiberNormSq_K1TwoFormHeatEvaluation (α : DifferentialForm I M 1) (x : M) :
    riemannianFiberNormSq g 0 1 x ((smoothFormToTensor g α).toSection x) =
      metricExteriorInnerAt g x (α x) (α x) := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, tensorInnerPointwise_eq_inner0S,
    form_tensor_unit_K1TwoFormHeatEvaluation]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 1 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 1 → Fin (Module.finrank ℝ (TangentSpace I x)),
    (α x) (fun i => b (j i)) * (α x) (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 1 : ℝ) = 1 by norm_num, one_mul] using
    (factorial_mul_metricExteriorInnerAt g x b hb (α x) (α x)).symm

omit [NeZero (Module.finrank ℝ E)] in
/-- For each positive time, evaluation of heat flow has one exterior-metric
bound uniform over the manifold and all alternating L² inputs. -/
theorem exists_uniform_oneFormHeat_evaluation_bound (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 1).range) (x : M),
      metricExteriorInnerAt g x ((smoothOneFormHeatSemigroup g o t ht f) x)
        ((smoothOneFormHeatSemigroup g o t ht f) x) ≤ C ^ 2 * ‖f‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C, hC, hbound⟩ := heat_tensor_uniform_bound_K1TwoFormHeatEvaluation g o t ht
  refine ⟨C, hC, fun f x => ?_⟩
  have h := hbound f x
  rw [form_tensor_fiberNormSq_K1TwoFormHeatEvaluation] at h
  linarith [metricExteriorInnerAt_self_nonneg g x ((smoothOneFormHeatSemigroup g o t ht f) x)]

omit [NeZero (Module.finrank ℝ E)] in
private def heatEvaluationLinear_K1TwoFormHeatEvaluation (t : ℝ) (ht : 0 < t) (x : M) :
    (tensorL2AlternatingProjection g 1).range →ₗ[ℝ]
      (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) where
  toFun f := (smoothOneFormHeatSemigroup g o t ht f) x
  map_add' f h := by
    change (smoothOneFormHeatSemigroup g o t ht (f + h)) x = _
    rw [map_add]
    rfl
  map_smul' a f := by
    change (smoothOneFormHeatSemigroup g o t ht (a • f)) x = _
    rw [map_smul]
    rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem heatEvaluationLinear_continuous_K1TwoFormHeatEvaluation (t : ℝ) (ht : 0 < t) (x : M) :
    Continuous (heatEvaluationLinear_K1TwoFormHeatEvaluation g o t ht x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
      (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
  let D := oneFormMetricData g x
  let F := TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W, F])
  obtain ⟨C, hC, hbound⟩ := heat_tensor_uniform_bound_K1TwoFormHeatEvaluation g o t ht
  have hL : Continuous (e.toLinearMap.comp (heatEvaluationLinear_K1TwoFormHeatEvaluation g o t ht x)) := by
    apply AddMonoidHomClass.continuous_of_bound _ C
    intro f
    change ‖e (heatEvaluationLinear_K1TwoFormHeatEvaluation g o t ht x f)‖ ≤ C * ‖f‖
    have h := hbound f x
    have hn : ‖e (heatEvaluationLinear_K1TwoFormHeatEvaluation g o t ht x f)‖ ^ 2 =
        riemannianFiberNormSq g 0 1 x
          ((smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f)).toSection x) := by
      rw [← real_inner_self_eq_norm_sq, ← MetricFiberData.ofInnerProductSpace_inner, he]
      rw [riemannianFiberNormSq_eq_tensorInnerPointwise,
        tensorInnerPointwise_eq_inner0S, form_tensor_unit_K1TwoFormHeatEvaluation]
      rfl
    rw [← hn] at h
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
      (by simpa only [mul_pow] using h)
  have h := e.symm.continuous.comp hL
  change Continuous (fun f => e.symm (e (heatEvaluationLinear_K1TwoFormHeatEvaluation g o t ht x f))) at h
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

omit [NeZero (Module.finrank ℝ E)] in
/-- Evaluation at a point of the actual smooth positive-time heat output,
bundled as a continuous linear map on alternating L² one-forms. -/
def oneFormHeatEvaluation (t : ℝ) (ht : 0 < t) (x : M) :
    (tensorL2AlternatingProjection g 1).range →L[ℝ]
      (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  ⟨heatEvaluationLinear_K1TwoFormHeatEvaluation g o t ht x, heatEvaluationLinear_continuous_K1TwoFormHeatEvaluation g o t ht x⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem oneFormHeatEvaluation_apply (t : ℝ) (ht : 0 < t) (x : M)
    (f : (tensorL2AlternatingProjection g 1).range) :
    oneFormHeatEvaluation g o t ht x f = (smoothOneFormHeatSemigroup g o t ht f) x := rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- Heat evaluation has a single exterior-metric bound at every time bounded
away from zero, uniformly over the manifold and all alternating L² inputs. -/
theorem exists_uniform_oneFormHeat_evaluation_bound_Ici (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (hat : a ≤ t)
      (f : (tensorL2AlternatingProjection g 1).range) (x : M),
      metricExteriorInnerAt g x ((smoothOneFormHeatSemigroup g o t (ha.trans_le hat) f) x)
        ((smoothOneFormHeatSemigroup g o t (ha.trans_le hat) f) x) ≤ C ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_oneFormHeat_evaluation_bound g o a ha
  refine ⟨C, hC, fun t hat f x => ?_⟩
  have he : smoothOneFormHeatSemigroup g o t (ha.trans_le hat) f =
      smoothOneFormHeatSemigroup g o a ha (oneFormHeatSemigroup g o (t - a) f) := by
    have h := smoothOneFormHeatSemigroup_apply_add g o a (t - a) ha
      (sub_nonneg.mpr hat) f
    simpa only [show a + (t - a) = t by ring] using h
  rw [he]
  exact (hbound (oneFormHeatSemigroup g o (t - a) f) x).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        ((oneFormHeatSemigroup g o).norm_apply_le (sub_nonneg.mpr hat) f) 2)
      (sq_nonneg C))

end PortOneFormHeatEvaluation


section PortOneFormHeatKernel
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The adjoint of heat evaluation for the actual tensor fiber metric and
its matching completed tensor L² inner product. -/
def oneFormHeatEvaluationAdjoint (t : ℝ) (ht : 0 < t) (x : M) :
    (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
      (tensorL2AlternatingProjection g 1).range :=
  let X := (tensorL2AlternatingProjection g 1).range
  let F := TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ
  let A : X →L[ℝ] F := oneFormHeatEvaluation g o t ht x
  let B : F →ₗ[ℝ] (X →L[ℝ] ℝ) :=
    { toFun v := ((oneFormMetricData g x).innerCLM v).comp A
      map_add' v w := by
        ext f
        change (oneFormMetricData g x).inner (v + w) (A f) =
          (oneFormMetricData g x).inner v (A f) + (oneFormMetricData g x).inner w (A f)
        simp only [MetricFiberData.inner, map_add, LinearMap.add_apply]
      map_smul' c v := by
        ext f
        change (oneFormMetricData g x).inner (c • v) (A f) =
          c * (oneFormMetricData g x).inner v (A f)
        simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul] }
  ((InnerProductSpace.toDual ℝ X).symm.toLinearEquiv.toLinearMap.comp B).toContinuousLinearMap

/-- The defining adjoint identity uses the actual metric at the evaluated point. -/
theorem oneFormHeatEvaluationAdjoint_inner (t : ℝ) (ht : 0 < t) (x : M)
    (v : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
    (f : (tensorL2AlternatingProjection g 1).range) :
    ⟪oneFormHeatEvaluationAdjoint g o t ht x v, f⟫_ℝ =
      (oneFormMetricData g x).inner v (oneFormHeatEvaluation g o t ht x f) := by
  unfold oneFormHeatEvaluationAdjoint
  change ⟪(InnerProductSpace.toDual ℝ (tensorL2AlternatingProjection g 1).range).symm
    (((oneFormMetricData g x).innerCLM v).comp (oneFormHeatEvaluation g o t ht x)), f⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- The heat kernel acts between the actual one-form fibers. The adjoint and
L² space both use the tensor metric, twice the exterior metric. -/
def oneFormHeatKernel (t : ℝ) (ht : 0 < t) (x y : M) :
    (TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (oneFormHeatEvaluation g o (t / 2) (half_pos ht) x).comp
    (oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y)

/-- Pairing the heat kernel is the Hilbert pairing of its two evaluation adjoints. -/
theorem oneFormHeatKernel_inner (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData g x).inner (oneFormHeatKernel g o t ht x y v) w =
      ⟪oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y v,
        oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w⟫_ℝ := by
  rw [(oneFormMetricData g x).inner_comm, real_inner_comm,
    oneFormHeatEvaluationAdjoint_inner]
  rfl

/-- Swapping the two points gives the fiber-metric adjoint of the heat kernel. -/
theorem oneFormHeatKernel_adjoint (t : ℝ) (ht : 0 < t) (x y : M) :
    MetricFiberData.adjoint (oneFormMetricData g y) (oneFormMetricData g x)
      (oneFormHeatKernel g o t ht x y).toLinearMap =
        (oneFormHeatKernel g o t ht y x).toLinearMap := by
  apply LinearMap.ext
  intro w
  apply (oneFormMetricData g y).flat.injective
  ext v
  change (oneFormMetricData g y).inner _ v = (oneFormMetricData g y).inner _ v
  rw [MetricFiberData.adjoint_inner, (oneFormMetricData g x).inner_comm]
  change (oneFormMetricData g x).inner (oneFormHeatKernel g o t ht x y v) w =
    (oneFormMetricData g y).inner (oneFormHeatKernel g o t ht y x w) v
  rw [oneFormHeatKernel_inner, oneFormHeatKernel_inner, real_inner_comm]

/-- The diagonal heat kernel is positive for the actual fiber metric. -/
theorem oneFormHeatKernel_inner_self_nonneg (t : ℝ) (ht : 0 < t) (x : M)
    (v : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    0 ≤ (oneFormMetricData g x).inner (oneFormHeatKernel g o t ht x x v) v := by
  rw [oneFormHeatKernel_inner]
  exact real_inner_self_nonneg

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem fiber_inner_eq_two_exterior_K1TwoFormHeatKernel (x : M)
    (v w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData g x).inner v w = metricExteriorInnerAt g x v w := by
  rw [oneFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 1 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 1 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 1 : ℝ) = 1 by norm_num, one_mul] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

private theorem kernel_row_pair_K1TwoFormHeatKernel (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData g x).inner w (oneFormHeatKernel g o t ht x y v) =
      (oneFormMetricData g y).inner v
        ((smoothOneFormHeatSemigroup g o (t / 2) (half_pos ht)
          (oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)) y) := by
  rw [(oneFormMetricData g x).inner_comm, oneFormHeatKernel_inner,
    oneFormHeatEvaluationAdjoint_inner, oneFormHeatEvaluation_apply]

omit [I.Boundaryless] in
private theorem smooth_inner_integral_K1TwoFormHeatKernel (α β : DifferentialForm I M 1) :
    ⟪smoothFormToAlternatingL2 g 1 α, smoothFormToAlternatingL2 g 1 β⟫_ℝ =
      ∫ y, (oneFormMetricData g y).inner (α y) (β y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  rw [smoothFormToAlternatingL2_inner]
  simp_rw [fiber_inner_eq_two_exterior_K1TwoFormHeatKernel]
  change ((Nat.factorial 1 : ℕ) : ℝ) * (∫ y, metricExteriorInnerAt g y (α y) (β y)
    ∂riemannianVolumeMeasure (I := I) (M := M) g) = _
  rw [Nat.factorial_one, Nat.cast_one, one_mul]

private theorem continuous_kernel_apply_K1TwoFormHeatKernel (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 1) :
    Continuous (fun y => oneFormHeatKernel g o t ht x y (α y)) := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
  let D := oneFormMetricData g x
  have hc (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
      Continuous (fun y => D.inner w (oneFormHeatKernel g o t ht x y (α y))) := by
    simp_rw [D, kernel_row_pair_K1TwoFormHeatKernel, fiber_inner_eq_two_exterior_K1TwoFormHeatKernel]
    exact (contMDiff_metricExteriorInnerAt g α _).continuous
  have he : (fun y => oneFormHeatKernel g o t ht x y (α y)) =
      fun y => ∑ i, D.inner (D.flat.symm (b.coord i))
        (oneFormHeatKernel g o t ht x y (α y)) • b i := by
    funext y
    simpa only [MetricFiberData.inner, LinearEquiv.apply_symm_apply, Module.Basis.coord_apply]
      using (b.sum_repr (oneFormHeatKernel g o t ht x y (α y))).symm
  rw [he]
  exact continuous_finsetSum _ (fun i _ => (hc _).smul continuous_const)

/-- Every smooth input gives an integrable section of the fixed output fiber. -/
theorem integrable_oneFormHeatKernel_apply (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 1) :
    Integrable (fun y => oneFormHeatKernel g o t ht x y (α y))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simpa using (continuous_kernel_apply_K1TwoFormHeatKernel g o t ht x α).continuousOn.integrableOn_compact
    isCompact_univ

private theorem kernel_integral_pair_K1TwoFormHeatKernel (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 1) (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (∫ y, (oneFormMetricData g x).inner w (oneFormHeatKernel g o t ht x y (α y))
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    (oneFormMetricData g x).inner w
      ((smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 α)) x) := by
  simp_rw [kernel_row_pair_K1TwoFormHeatKernel]
  rw [← smooth_inner_integral_K1TwoFormHeatKernel, smoothOneFormHeatSemigroup_toL2]
  have hs := (oneFormHeatSemigroup_isSelfAdjoint g o (half_pos ht).le).isSymmetric
    (smoothFormToAlternatingL2 g 1 α)
    (oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)
  change ⟪oneFormHeatSemigroup g o (t / 2) (smoothFormToAlternatingL2 g 1 α),
      oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w⟫_ℝ =
    ⟪smoothFormToAlternatingL2 g 1 α, oneFormHeatSemigroup g o (t / 2)
      (oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)⟫_ℝ at hs
  rw [← hs, real_inner_comm, oneFormHeatEvaluationAdjoint_inner, oneFormHeatEvaluation_apply]
  have h := smoothOneFormHeatSemigroup_apply_add g o (t / 2) (t / 2)
    (half_pos ht) (half_pos ht).le (smoothFormToAlternatingL2 g 1 α)
  have he : t / 2 + t / 2 = t := by ring
  simpa only [he] using (congrArg (fun β : DifferentialForm I M 1 =>
    (oneFormMetricData g x).inner w (β x)) h).symm

/-- Integrating the canonical kernel recovers the actual smooth heat output. -/
theorem oneFormHeatKernel_integral (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 1) :
    (∫ y, oneFormHeatKernel g o t ht x y (α y)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
        (smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 α)) x := by
  apply (oneFormMetricData g x).flat.injective
  ext w
  change (oneFormMetricData g x).inner _ w = (oneFormMetricData g x).inner _ w
  rw [(oneFormMetricData g x).inner_comm _ w, (oneFormMetricData g x).inner_comm _ w]
  calc
    _ = ∫ y, (oneFormMetricData g x).inner w (oneFormHeatKernel g o t ht x y (α y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      (((oneFormMetricData g x).innerCLM w).integral_comp_comm
        (integrable_oneFormHeatKernel_apply g o t ht x α)).symm
    _ = _ := kernel_integral_pair_K1TwoFormHeatKernel g o t ht x α w

end PortOneFormHeatKernel


section PortOneFormHeatKernelSpectral
attribute [local instance] oneFormFiberFiniteDimensional_fmd
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private abbrev Mode_K1TwoFormHeatKernelSpectral (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))

/-- The complete smooth eigenbasis expands every matrix coefficient of the
actual heat kernel in the matching tensor fiber metric. -/
theorem hasSum_oneFormHeatKernel_inner (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    HasSum (fun i : Mode_K1TwoFormHeatKernelSpectral g =>
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t) *
        (oneFormMetricData g y).inner v (hodgeOneFormEigenform g o i y) *
        (oneFormMetricData g x).inner (hodgeOneFormEigenform g o i x) w)
      ((oneFormMetricData g x).inner (oneFormHeatKernel g o t ht x y v) w) := by
  rw [oneFormHeatKernel_inner]
  apply ((oneFormCurvatureShiftedResolventEigenbasis g).hasSum_inner_mul_inner
    (oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y v)
    (oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)).congr_fun
  intro i
  change _ = ⟪oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y v,
      oneFormCurvatureShiftedResolventEigenbasis g i⟫_ℝ *
    ⟪oneFormCurvatureShiftedResolventEigenbasis g i,
      oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w⟫_ℝ
  rw [← real_inner_comm (oneFormCurvatureShiftedResolventEigenbasis g i)
    (oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)]
  rw [oneFormHeatEvaluationAdjoint_inner, oneFormHeatEvaluationAdjoint_inner]
  simp only [oneFormHeatEvaluation_apply,
    smoothOneFormHeatSemigroup_eigenbasis, DifferentialForm.smul_apply]
  rw [(oneFormMetricData g x).inner_comm (hodgeOneFormEigenform g o i x) w]
  simp only [MetricFiberData.inner, map_smul, smul_eq_mul]
  have hw : Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * (t / 2)) ^ 2 =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [← hw]
  ring

end PortOneFormHeatKernelSpectral


section PortOneFormHeatKernelPairingContinuity
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem initialPairing_fiber_inner_K1TwoFormHeatKernelPairingContinuity (x : M)
    (v w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData g x).inner v w = metricExteriorInnerAt g x v w := by
  rw [oneFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 1 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 1 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 1 : ℝ) = 1 by norm_num, one_mul] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

private theorem initialPairing_kernel_row_pair_K1TwoFormHeatKernelPairingContinuity (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData g x).inner w (oneFormHeatKernel g o t ht x y v) =
      (oneFormMetricData g y).inner v
        ((smoothOneFormHeatSemigroup g o (t / 2) (half_pos ht)
          (oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w)) y) := by
  rw [(oneFormMetricData g x).inner_comm, oneFormHeatKernel_inner,
    oneFormHeatEvaluationAdjoint_inner, oneFormHeatEvaluation_apply]

/-- Applying a fixed positive-time kernel row to a smooth one-form gives a
continuous function valued in the fixed output fiber. -/
theorem continuous_oneFormHeatKernel_apply (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 1) :
    Continuous (fun y => oneFormHeatKernel g o t ht x y (α y)) := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
  let D := oneFormMetricData g x
  have hc (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
      Continuous (fun y => D.inner w (oneFormHeatKernel g o t ht x y (α y))) := by
    simp_rw [D, initialPairing_kernel_row_pair_K1TwoFormHeatKernelPairingContinuity, initialPairing_fiber_inner_K1TwoFormHeatKernelPairingContinuity]
    exact (contMDiff_metricExteriorInnerAt g α _).continuous
  have he : (fun y => oneFormHeatKernel g o t ht x y (α y)) =
      fun y => ∑ i, D.inner (D.flat.symm (b.coord i))
        (oneFormHeatKernel g o t ht x y (α y)) • b i := by
    funext y
    simpa only [MetricFiberData.inner, LinearEquiv.apply_symm_apply, Module.Basis.coord_apply]
      using (b.sum_repr (oneFormHeatKernel g o t ht x y (α y))).symm
  rw [he]
  exact continuous_finsetSum _ (fun i _ => (hc _).smul continuous_const)

end PortOneFormHeatKernelPairingContinuity


section PortOneFormHeatTimeRegularity
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private theorem heat_deriv_K1TwoFormHeatTimeRegularity {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 1).range) :
    HasDerivAt (fun s => oneFormHeatSemigroup g o s f)
      (oneFormHeatSemigroupDeriv g o t ht f) t := by
  have h := oneFormHeatSemigroup_hasDerivAt g o ht f
  rw [hodgeLaplacianOneFormL2_heatSemigroup g o ht f, neg_neg] at h
  exact h

private theorem heat_deriv_add_K1TwoFormHeatTimeRegularity (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (f : (tensorL2AlternatingProjection g 1).range) :
    oneFormHeatSemigroupDeriv g o (a + b) (by positivity) f =
      oneFormHeatSemigroup g o a (oneFormHeatSemigroupDeriv g o b hb f) := by
  have hleft := (heat_deriv_K1TwoFormHeatTimeRegularity g o (show 0 < a + b by positivity) f).scomp b
    ((hasDerivAt_id b).const_add a)
  have hright := (oneFormHeatSemigroup g o a).hasFDerivAt.comp_hasDerivAt b
    (heat_deriv_K1TwoFormHeatTimeRegularity g o hb f)
  have he : (fun s => oneFormHeatSemigroup g o (a + s) f) =ᶠ[nhds b]
      (fun s => oneFormHeatSemigroup g o a (oneFormHeatSemigroup g o s f)) := by
    filter_upwards [eventually_gt_nhds hb] with s hs
    exact congrArg (fun L => L f) ((oneFormHeatSemigroup g o).apply_add a s ha hs.le)
  simpa only [one_smul] using (hleft.congr_of_eventuallyEq he.symm).unique hright

private theorem smooth_heat_laplacian_toL2_K1TwoFormHeatTimeRegularity (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 1).range) :
    smoothFormToAlternatingL2 g 1
        (metricHodgeLaplacianOneForm g o (smoothOneFormHeatSemigroup g o t ht f)) =
      -oneFormHeatSemigroupDeriv g o t ht f := by
  rw [← hodgeLaplacianOneFormL2_smoothFormToAlternatingL2]
  have he : (⟨smoothFormToAlternatingL2 g 1 (smoothOneFormHeatSemigroup g o t ht f),
      smoothFormToAlternatingL2_mem_hodgeLaplacianOneFormL2_domain g o _⟩ :
      (hodgeLaplacianOneFormL2 g).domain) =
    ⟨oneFormHeatSemigroup g o t f,
      oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain g o ht f⟩ :=
    Subtype.ext (smoothOneFormHeatSemigroup_toL2 g o t ht f)
  rw [he, hodgeLaplacianOneFormL2_heatSemigroup]

private theorem smooth_heat_deriv_factor_K1TwoFormHeatTimeRegularity (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (f : (tensorL2AlternatingProjection g 1).range) :
    smoothOneFormHeatSemigroup g o a ha (oneFormHeatSemigroupDeriv g o b hb f) =
      -metricHodgeLaplacianOneForm g o
        (smoothOneFormHeatSemigroup g o (a + b) (by positivity) f) := by
  apply smoothFormToAlternatingL2_injective g 1
  rw [smoothOneFormHeatSemigroup_toL2, map_neg, smooth_heat_laplacian_toL2_K1TwoFormHeatTimeRegularity, neg_neg]
  exact (heat_deriv_add_K1TwoFormHeatTimeRegularity g o a b ha.le hb f).symm

/-- At every positive time the smooth heat flow solves the geometric Hodge heat
 equation at each point, for arbitrary alternating L² initial data. The function
 is extended by zero outside positive times solely to state the ordinary real
 derivative; the asserted derivative is at a strictly positive time. -/
theorem hasDerivAt_smoothOneFormHeatSemigroup (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 1).range) (x : M) :
    HasDerivAt (fun s => if hs : 0 < s then
        smoothOneFormHeatSemigroup g o s hs f x else 0)
      (-(metricHodgeLaplacianOneForm g o (smoothOneFormHeatSemigroup g o t ht f)) x) t := by
  let a := t / 2
  have ha : 0 < a := half_pos ht
  have hb : 0 < t - a := by dsimp [a]; linarith
  have hd := (heat_deriv_K1TwoFormHeatTimeRegularity g o hb f).scomp t ((hasDerivAt_id t).sub_const a)
  have hpoint := (oneFormHeatEvaluation g o a ha x).hasFDerivAt.comp_hasDerivAt t hd
  have he : (fun s => if hs : 0 < s then smoothOneFormHeatSemigroup g o s hs f x else 0)
      =ᶠ[nhds t] (fun s => oneFormHeatEvaluation g o a ha x
        (oneFormHeatSemigroup g o (s - a) f)) := by
    filter_upwards [eventually_gt_nhds (show a < t by linarith)] with s hs
    rw [dite_eq_left (lt_trans ha hs), oneFormHeatEvaluation_apply]
    have hh := smoothOneFormHeatSemigroup_apply_add g o a (s - a) ha (by linarith) f
    have hab : a + (s - a) = s := by ring
    simpa only [hab] using congrArg (fun α : DifferentialForm I M 1 => α x) hh
  have hv : oneFormHeatEvaluation g o a ha x
      (oneFormHeatSemigroupDeriv g o (t - a) hb f) =
        -(metricHodgeLaplacianOneForm g o (smoothOneFormHeatSemigroup g o t ht f)) x := by
    rw [oneFormHeatEvaluation_apply, smooth_heat_deriv_factor_K1TwoFormHeatTimeRegularity g o a (t - a) ha hb f]
    simp only [show a + (t - a) = t by ring, DifferentialForm.neg_apply]
    exact neg_one_smul ℝ
      ((metricHodgeLaplacianOneForm g o (smoothOneFormHeatSemigroup g o t ht f)) x)
  simpa only [one_smul, hv] using hpoint.congr_of_eventuallyEq he

end PortOneFormHeatTimeRegularity


section PortOneFormHeatKernelTimeRegularity
attribute [local instance] oneFormFiberFiniteDimensional_fmd
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- Heat evaluation and its adjoint may be split at any two positive times. -/
theorem oneFormHeatKernel_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : M) :
    oneFormHeatKernel g o (a + b) (add_pos ha hb) x y =
      (oneFormHeatEvaluation g o a ha x).comp
        (oneFormHeatEvaluationAdjoint g o b hb y) := by
  apply ContinuousLinearMap.ext
  intro v
  apply (oneFormMetricData g x).flat.injective
  ext w
  change (oneFormMetricData g x).inner (oneFormHeatKernel g o (a + b) _ x y v) w =
    (oneFormMetricData g x).inner
      (oneFormHeatEvaluation g o a ha x (oneFormHeatEvaluationAdjoint g o b hb y v)) w
  rw [(oneFormMetricData g x).inner_comm
    (oneFormHeatEvaluation g o a ha x (oneFormHeatEvaluationAdjoint g o b hb y v)) w,
    ← oneFormHeatEvaluationAdjoint_inner, real_inner_comm]
  apply (hasSum_oneFormHeatKernel_inner g o (a + b) (add_pos ha hb) x y v w).unique
  apply ((oneFormCurvatureShiftedResolventEigenbasis g).hasSum_inner_mul_inner
    (oneFormHeatEvaluationAdjoint g o b hb y v)
    (oneFormHeatEvaluationAdjoint g o a ha x w)).congr_fun
  intro i
  rw [← real_inner_comm (oneFormCurvatureShiftedResolventEigenbasis g i)
    (oneFormHeatEvaluationAdjoint g o a ha x w)]
  rw [oneFormHeatEvaluationAdjoint_inner, oneFormHeatEvaluationAdjoint_inner]
  simp only [oneFormHeatEvaluation_apply, smoothOneFormHeatSemigroup_eigenbasis,
    DifferentialForm.smul_apply]
  rw [(oneFormMetricData g x).inner_comm (hodgeOneFormEigenform g o i x) w]
  simp only [MetricFiberData.inner, map_smul, smul_eq_mul]
  have he : Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * (a + b)) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * a) *
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) * b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- The kernel column associated to a fixed input point and covector is an
actual smooth one-form on the output manifold. -/
def oneFormHeatKernelColumn (t : ℝ) (ht : 0 < t) (y : M)
    (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) : DifferentialForm I M 1 :=
  smoothOneFormHeatSemigroup g o (t / 2) (half_pos ht)
    (oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y v)

/-- The column agrees pointwise with the evaluation-adjoint heat kernel. -/
@[simp] theorem oneFormHeatKernelColumn_apply (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormHeatKernelColumn g o t ht y v x = oneFormHeatKernel g o t ht x y v := rfl

/-- At every positive time the actual heat kernel solves the geometric Hodge
heat equation in its output variable. The zero extension only makes the time
function total and has no role at the positive time where the derivative is taken. -/
theorem hasDerivAt_oneFormHeatKernel (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) :
    HasDerivAt (fun s => if hs : 0 < s then oneFormHeatKernel g o s hs x y v else 0)
      (-(metricHodgeLaplacianOneForm g o (oneFormHeatKernelColumn g o t ht y v)) x) t := by
  let b := t / 2
  have hb : 0 < b := half_pos ht
  have ha : 0 < t - b := by dsimp [b]; linarith
  let f := oneFormHeatEvaluationAdjoint g o b hb y v
  have hd := (hasDerivAt_smoothOneFormHeatSemigroup g o (t - b) ha f x).scomp t
    ((hasDerivAt_id t).sub_const b)
  have he : (fun s => if hs : 0 < s then oneFormHeatKernel g o s hs x y v else 0)
      =ᶠ[nhds t] (fun s => if hs : 0 < s - b then
        smoothOneFormHeatSemigroup g o (s - b) hs f x else 0) := by
    filter_upwards [eventually_gt_nhds (show b < t by linarith)] with s hs
    rw [dite_eq_left (lt_trans hb hs), dite_eq_left (sub_pos.mpr hs)]
    have hsum : s - b + b = s := sub_add_cancel s b
    have hk := oneFormHeatKernel_add g o (s - b) b (sub_pos.mpr hs) hb x y
    have happ := congrArg (fun L => L v) hk
    simpa only [hsum, ContinuousLinearMap.comp_apply, oneFormHeatEvaluation_apply, f] using happ
  have hcol : smoothOneFormHeatSemigroup g o (t - b) ha f =
      oneFormHeatKernelColumn g o t ht y v := by
    have ht' : t - b = t / 2 := by dsimp [b]; ring
    simp only [ht', f, b, oneFormHeatKernelColumn]
  simpa only [one_smul, hcol] using hd.congr_of_eventuallyEq he

end PortOneFormHeatKernelTimeRegularity


section PortOneFormHeatKernelConvolution
open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The composition of two positive-time kernels is Bochner integrable in the
intermediate point, in the fixed output fiber. -/
theorem integrable_oneFormHeatKernel_convolution (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (x y : M) (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) :
    Integrable (fun z => oneFormHeatKernel g o s hs x z
        (oneFormHeatKernel g o t ht z y v)) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  simpa only [oneFormHeatKernelColumn_apply] using
    integrable_oneFormHeatKernel_apply g o s hs x (oneFormHeatKernelColumn g o t ht y v)

/-- Integrating the composition of two actual heat kernels gives the kernel
at the sum of their times, with the same Riemannian volume and fiber metrics. -/
theorem integral_oneFormHeatKernel_convolution (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (x y : M) (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) :
    (∫ z, oneFormHeatKernel g o s hs x z (oneFormHeatKernel g o t ht z y v)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = oneFormHeatKernel g o (s + t) (add_pos hs ht) x y v := by
  change (∫ z, oneFormHeatKernel g o s hs x z (oneFormHeatKernelColumn g o t ht y v z)
    ∂riemannianVolumeMeasure (I := I) (M := M) g) = _
  rw [oneFormHeatKernel_integral, oneFormHeatKernelColumn,
    smoothOneFormHeatSemigroup_toL2, ← smoothOneFormHeatSemigroup_apply_add g o s (t / 2)
      hs (half_pos ht).le]
  have he : s + t / 2 + t / 2 = s + t := by ring
  have hk := oneFormHeatKernel_add g o (s + t / 2) (t / 2)
    (add_pos hs (half_pos ht)) (half_pos ht) x y
  simpa only [he, ContinuousLinearMap.comp_apply, oneFormHeatEvaluation_apply] using
    (congrArg (fun L => L v) hk).symm

end PortOneFormHeatKernelConvolution


section PortOneFormHeatDecay
open Bundle Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace ENNReal


private theorem norm_le_of_repr_bound_K1TwoFormHeatDecay
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (x y : V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖b.repr x i‖ ≤ C * ‖b.repr y i‖) : ‖x‖ ≤ C * ‖y‖ := by
  have hp : ‖b.repr x‖ ≤ ‖C • b.repr y‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro i
    simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hC] using h i
  simpa only [b.repr.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hp

private theorem heat_norm_le_of_spectral_gap_K1TwoFormHeatDecay
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (b : HilbertBasis ι ℝ V) (R : V →L[ℝ] V) (hR : IsSelfAdjoint R)
    (w : ι → ℝ) (hb : ∀ i, R (b i) = w i • b i) (c : ℝ)
    (S : V →L[ℝ] V) (δ t : ℝ) (ht : 0 ≤ t)
    (hS : ∀ f i, b.repr (S f) i = Real.exp (-((w i)⁻¹ - c) * t) * b.repr f i)
    (hgap : ∀ i, (w i)⁻¹ - c = 0 ∨ δ ≤ (w i)⁻¹ - c) :
    ‖S - (eigenspace R.toLinearMap c⁻¹).starProjection‖ ≤ Real.exp (-δ * t) := by
  let K := eigenspace R.toLinearMap c⁻¹
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro f
  change ‖S f - K.starProjection f‖ ≤ _
  apply norm_le_of_repr_bound_K1TwoFormHeatDecay b _ f (Real.exp_pos _).le
  intro i
  have hP : b.repr (K.starProjection f) i = inner ℝ (K.starProjection (b i)) f := by
    rw [b.repr_apply_apply]
    exact (K.starProjection_isSymmetric (b i) f).symm
  have hiEig : b i ∈ eigenspace R.toLinearMap (w i) := mem_eigenspace_iff.mpr (hb i)
  simp only [map_sub, lp.coeFn_sub, Pi.sub_apply]
  rw [hS]
  by_cases hi : (w i)⁻¹ - c = 0
  · have hiInv : (w i)⁻¹ = c := sub_eq_zero.mp hi
    have hiVal : w i = c⁻¹ := by
      rw [← hiInv, inv_inv]
    have hmem : b i ∈ K := by
      change b i ∈ eigenspace R.toLinearMap c⁻¹
      rw [← hiVal]
      exact hiEig
    have hp : K.starProjection (b i) = b i := Submodule.starProjection_eq_self_iff.mpr hmem
    have hcoeff : b.repr (K.starProjection f) i = b.repr f i := by
      rw [hP, hp, b.repr_apply_apply]
    rw [hcoeff]
    change ‖Real.exp (-((w i)⁻¹ - c) * t) * b.repr f i - b.repr f i‖ ≤ _
    rw [hi, neg_zero, zero_mul, Real.exp_zero, one_mul, sub_self, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · have hm : c⁻¹ ≠ w i := by
      intro he
      apply hi
      rw [← he, inv_inv, sub_self]
    have hp : K.starProjection (b i) = 0 := by
      apply (K.starProjection_apply_eq_zero_iff).mpr
      intro v hv
      exact hR.isSymmetric.orthogonalFamily_eigenspaces hm ⟨v, hv⟩ ⟨b i, hiEig⟩
    have hcoeff : b.repr (K.starProjection f) i = 0 := by rw [hP, hp, inner_zero_left]
    rw [hcoeff, sub_zero, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hrate := (hgap i).resolve_left hi
    nlinarith [mul_le_mul_of_nonneg_right hrate ht]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Heat flow converges exponentially in operator norm to the actual Hodge
kernel projection, with a positive decay rate produced from compact geometry. -/
theorem exists_oneFormHeatSemigroup_exponentialDecay
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t →
      ‖oneFormHeatSemigroup g o t -
        (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1)⁻¹).starProjection‖ ≤
        Real.exp (-δ * t) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_hodgeLaplacianOneFormL2_spectralGap g o
  refine ⟨δ, hδ, fun t ht => ?_⟩
  exact heat_norm_le_of_spectral_gap_K1TwoFormHeatDecay (oneFormCurvatureShiftedResolventEigenbasis g)
    (oneFormCurvatureShiftedResolvent g) (oneFormCurvatureShiftedResolvent_isSelfAdjoint g)
    (fun i => (i.1 : ℝ)) (oneFormCurvatureShiftedResolventEigenbasis_apply g)
    (‖alternatingL2OneFormCurvaturePotential g‖ + 1) (oneFormHeatSemigroup g o t) δ t ht
    (fun f i => oneFormHeatSemigroup_repr_apply g o ht f i)
    (fun i => hgap (i.1 : ℝ) i.1.property)

end PortOneFormHeatDecay


section PortOneFormHeatCompactness
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- At positive time the actual Hodge heat operator is compact. -/
theorem oneFormHeatSemigroup_isCompactOperator
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t) : IsCompactOperator (oneFormHeatSemigroup g o t) := by
  let B := (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
    oneFormHeatSemigroup g o t - oneFormHeatSemigroupDeriv g o t ht
  have hfactor : (oneFormCurvatureShiftedResolvent g).comp B =
      oneFormHeatSemigroup g o t := by
    apply ContinuousLinearMap.ext
    intro f
    have h := oneFormCurvatureShiftedResolvent_hodgeLaplacianOneFormL2 g
      ⟨oneFormHeatSemigroup g o t f,
        oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain g o ht f⟩
    rw [hodgeLaplacianOneFormL2_heatSemigroup] at h
    change oneFormCurvatureShiftedResolvent g
      ((‖alternatingL2OneFormCurvaturePotential g‖ + 1) • oneFormHeatSemigroup g o t f -
        oneFormHeatSemigroupDeriv g o t ht f) = oneFormHeatSemigroup g o t f
    rw [sub_eq_add_neg, add_comm]
    exact h
  rw [← hfactor]
  exact (oneFormCurvatureShiftedResolvent_isCompactOperator g).comp_clm B

/-- No L² direction is orthogonal to the heat range at a finite nonnegative time. -/
theorem oneFormHeatSemigroup_denseRange
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t) : DenseRange (oneFormHeatSemigroup g o t) := by
  change Dense ((oneFormHeatSemigroup g o t).range :
    Set (tensorL2AlternatingProjection g 1).range)
  have hs : (oneFormHeatSemigroup g o t).IsSymmetric :=
    (oneFormHeatSemigroup_isSelfAdjoint g o ht).isSymmetric
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, hs.orthogonal_range]
  exact LinearMap.ker_eq_bot.mpr (oneFormHeatSemigroup_injective g o ht)

end PortOneFormHeatCompactness

end IndexTheory

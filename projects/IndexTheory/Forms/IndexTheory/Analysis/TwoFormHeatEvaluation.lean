import IndexTheory.Analysis.TwoFormHeatSmoothing
import Mathlib.Analysis.Normed.Operator.Banach
import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology

/-! # Bounded point evaluation of positive-time two-form heat flow -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
variable [NeZero (Module.finrank ℝ E)]

private def heatSobolevLinear (σ t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →ₗ[ℝ] TensorHs g 0 2 σ :=
  (ccToHsLin g 2 σ).comp ((smoothFormToTensor g).comp (smoothTwoFormHeatSemigroup g o t ht))

private theorem heatSobolevLinear_toL2 {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) hσ
        (heatSobolevLinear g o σ t ht f) =
      (twoFormHeatSemigroup g o t f : TensorL2 0 2 g) := by
  change tensorHsToL2 _ hσ
    (ccTensorToHs g 2 σ (smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f))) = _
  rw [tensorHsToL2_ccTensorToHs]
  exact congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL2 g o t ht f)

private theorem heatSobolevLinear_continuous {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    Continuous (heatSobolevLinear g o σ t ht) := by
  let hc := tensorResolventL2_isCompactOperator g 0 2
  let J := tensorHsToL2 hc hσ
  apply (heatSobolevLinear g o σ t ht).continuous_of_seq_closed_graph
  intro u x y hux huy
  apply tensorHsToL2_injective hσ
  have hy := (J.continuous.tendsto y).comp huy
  have hy' : Filter.Tendsto
      (fun n => (twoFormHeatSemigroup g o t (u n) : TensorL2 0 2 g))
      Filter.atTop (nhds (J y)) := by
    change Filter.Tendsto (fun n => J (heatSobolevLinear g o σ t ht (u n)))
      Filter.atTop (nhds (J y)) at hy
    simpa only [J, heatSobolevLinear_toL2] using hy
  have hx := (((tensorL2AlternatingProjection g 2).range.subtypeL.comp
    (twoFormHeatSemigroup g o t)).continuous.tendsto x).comp hux
  exact (tendsto_nhds_unique hy' hx).trans (heatSobolevLinear_toL2 g o hσ t ht x).symm

private def heatSobolevCLM (σ : ℝ) (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ] TensorHs g 0 2 σ :=
  ⟨heatSobolevLinear g o σ t ht, heatSobolevLinear_continuous g o hσ t ht⟩

private theorem heat_tensor_uniform_bound (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 2).range) (x : M),
      riemannianFiberNormSq g 0 2 x
        ((smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f)).toSection x) ≤
          C ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 2
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g 2 3
  let A := heatSobolevCLM g o 3 (by norm_num) t ht
  refine ⟨C₀ * C₁ * ‖A‖, by positivity, fun f x => ?_⟩
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f)
  have hp := hpoint S x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 2 j S‖) ≤
      C₁ * (‖A‖ * ‖f‖) := by
    exact (hjet S).trans (mul_le_mul_of_nonneg_left (A.le_opNorm f) hC₁)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 2 j S‖ ^ 2) ≤
      (C₁ * (‖A‖ * ‖f‖)) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * (‖A‖ * ‖f‖)) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = _ := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private theorem form_tensor_unit (α : DifferentialForm I M 2) (x : M) :
    (smoothFormToTensor g α).toSection x (unitZeroSec (I := I) (M := M) x) =
      (α x).toContinuousMultilinearMap := by
  ext v
  change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
    (unitZeroSec (I := I) (M := M) x)) • (α x) v = (α x) v
  change (1 : ℝ) • (α x) v = (α x) v
  exact one_smul _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private theorem form_tensor_fiberNormSq (α : DifferentialForm I M 2) (x : M) :
    riemannianFiberNormSq g 0 2 x ((smoothFormToTensor g α).toSection x) =
      2 * metricExteriorInnerAt g x (α x) (α x) := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, tensorInnerPointwise_eq_inner0S,
    form_tensor_unit]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    (α x) (fun i => b (j i)) * (α x) (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb (α x) (α x)).symm

omit [NeZero (Module.finrank ℝ E)] in
/-- For each positive time, evaluation of heat flow has one exterior-metric
bound uniform over the manifold and all alternating L² inputs. -/
theorem exists_uniform_twoFormHeat_evaluation_bound (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 2).range) (x : M),
      metricExteriorInnerAt g x ((smoothTwoFormHeatSemigroup g o t ht f) x)
        ((smoothTwoFormHeatSemigroup g o t ht f) x) ≤ C ^ 2 * ‖f‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C, hC, hbound⟩ := heat_tensor_uniform_bound g o t ht
  refine ⟨C, hC, fun f x => ?_⟩
  have h := hbound f x
  rw [form_tensor_fiberNormSq] at h
  linarith [metricExteriorInnerAt_self_nonneg g x ((smoothTwoFormHeatSemigroup g o t ht f) x)]

omit [NeZero (Module.finrank ℝ E)] in
private def heatEvaluationLinear (t : ℝ) (ht : 0 < t) (x : M) :
    (tensorL2AlternatingProjection g 2).range →ₗ[ℝ]
      (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) where
  toFun f := (smoothTwoFormHeatSemigroup g o t ht f) x
  map_add' f h := by
    change (smoothTwoFormHeatSemigroup g o t ht (f + h)) x = _
    rw [map_add]
    rfl
  map_smul' a f := by
    change (smoothTwoFormHeatSemigroup g o t ht (a • f)) x = _
    rw [map_smul]
    rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem heatEvaluationLinear_continuous (t : ℝ) (ht : 0 < t) (x : M) :
    Continuous (heatEvaluationLinear g o t ht x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
  let D := twoFormMetricData g x
  let F := TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W, F])
  obtain ⟨C, hC, hbound⟩ := heat_tensor_uniform_bound g o t ht
  have hL : Continuous (e.toLinearMap.comp (heatEvaluationLinear g o t ht x)) := by
    apply AddMonoidHomClass.continuous_of_bound _ C
    intro f
    change ‖e (heatEvaluationLinear g o t ht x f)‖ ≤ C * ‖f‖
    have h := hbound f x
    have hn : ‖e (heatEvaluationLinear g o t ht x f)‖ ^ 2 =
        riemannianFiberNormSq g 0 2 x
          ((smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f)).toSection x) := by
      rw [← real_inner_self_eq_norm_sq, ← MetricFiberData.ofInnerProductSpace_inner, he]
      rw [riemannianFiberNormSq_eq_tensorInnerPointwise,
        tensorInnerPointwise_eq_inner0S, form_tensor_unit]
      rfl
    rw [← hn] at h
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
      (by simpa only [mul_pow] using h)
  have h := e.symm.continuous.comp hL
  change Continuous (fun f => e.symm (e (heatEvaluationLinear g o t ht x f))) at h
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

omit [NeZero (Module.finrank ℝ E)] in
/-- Evaluation at a point of the actual smooth positive-time heat output,
bundled as a continuous linear map on alternating L² two-forms. -/
def twoFormHeatEvaluation (t : ℝ) (ht : 0 < t) (x : M) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  ⟨heatEvaluationLinear g o t ht x, heatEvaluationLinear_continuous g o t ht x⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem twoFormHeatEvaluation_apply (t : ℝ) (ht : 0 < t) (x : M)
    (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormHeatEvaluation g o t ht x f = (smoothTwoFormHeatSemigroup g o t ht f) x := rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- Heat evaluation has a single exterior-metric bound at every time bounded
away from zero, uniformly over the manifold and all alternating L² inputs. -/
theorem exists_uniform_twoFormHeat_evaluation_bound_Ici (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (hat : a ≤ t)
      (f : (tensorL2AlternatingProjection g 2).range) (x : M),
      metricExteriorInnerAt g x ((smoothTwoFormHeatSemigroup g o t (ha.trans_le hat) f) x)
        ((smoothTwoFormHeatSemigroup g o t (ha.trans_le hat) f) x) ≤ C ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_twoFormHeat_evaluation_bound g o a ha
  refine ⟨C, hC, fun t hat f x => ?_⟩
  have he : smoothTwoFormHeatSemigroup g o t (ha.trans_le hat) f =
      smoothTwoFormHeatSemigroup g o a ha (twoFormHeatSemigroup g o (t - a) f) := by
    have h := smoothTwoFormHeatSemigroup_apply_add g o a (t - a) ha
      (sub_nonneg.mpr hat) f
    simpa only [show a + (t - a) = t by ring] using h
  rw [he]
  exact (hbound (twoFormHeatSemigroup g o (t - a) f) x).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        ((twoFormHeatSemigroup g o).norm_apply_le (sub_nonneg.mpr hat) f) 2)
      (sq_nonneg C))

end IndexTheory.Analysis

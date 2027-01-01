import Continuation.SignatureRoughCompactness.Neighborhood
import Continuation.SignatureRoughCompactness.FiniteObservations
import Continuation.SignatureHodgeRoughDomain.Domain
import Smoothability.Analysis.FiniteCompactDomination

/-! Rellich compactness of the full ordered covariant tensor H¹ inclusion in every degree. -/
noncomputable section
open Bundle Set MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.TensorMetric DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology BigOperators RealInnerProductSpace

namespace IndexTheory.Analysis

private theorem integral_le_sum_setIntegral_of_cover {Y ι : Type*} [MeasurableSpace Y]
    [Fintype ι] (μ : Measure Y) (U : ι → Set Y) (hU : ∀ i, MeasurableSet (U i))
    (hcover : (⋃ i, U i) = univ) {f : Y → ℝ} (hf : Integrable f μ) (h0 : ∀ y, 0 ≤ f y) :
    (∫ y, f y ∂μ) ≤ ∑ i, ∫ y in U i, f y ∂μ := by
  classical
  let v (i : ι) := (U i).indicator f
  have hv (i : ι) : Integrable (v i) μ := hf.indicator (hU i)
  have hle (y : Y) : f y ≤ ∑ i, v i y := by
    have hy : y ∈ ⋃ i, U i := hcover.symm ▸ mem_univ y
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    calc
      f y = v i y := (indicator_of_mem hi f).symm
      _ ≤ ∑ j, v j y := Finset.single_le_sum
        (fun j _ => indicator_nonneg (fun x _ => h0 x) y) (Finset.mem_univ i)
  calc
    (∫ y, f y ∂μ) ≤ ∫ y, ∑ i, v i y ∂μ :=
      integral_mono hf (integrable_finsetSum _ (fun i _ => hv i)) hle
    _ = ∑ i, ∫ y in U i, f y ∂μ := by
      rw [integral_finsetSum _ (fun i _ => hv i)]
      exact Finset.sum_congr rfl fun i _ => integral_indicator (hU i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
/-- The actual H¹ to L² inclusion of all covariant tensors is compact in each degree. -/
theorem tensorH1ComplToTensorL2_covariant_isCompactOperator (g : SmoothRiemannianMetric I M)
    (k : ℕ) :
    IsCompactOperator (TensorH1ComplToTensorL2 g 0 k) := by
  classical
  obtain ⟨tests, htests⟩ := exists_finset_tensor0SMetric_observations g k
  choose U hUa V C hC T hT htest using fun a : M =>
    exists_compact_tensor_chart_tests g a BoundarylessManifold.isInteriorPoint k
  obtain ⟨charts, hh⟩ := CompactSpace.elim_nhds_subcover (fun a => (U a : Set M))
    (fun a => (U a).isOpen.mem_nhds (hUa a))
  have hcover : (⋃ i : charts, (U i : Set M)) = univ := by
    simpa only [iUnion_subtype, Finset.mem_coe, top_eq_univ] using hh
  let μ := riemannianVolumeMeasure I M g
  let _ : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hs (S : SmoothCcTensorH1 g 0 k) :
      ‖TensorH1ComplToTensorL2 g 0 k (S : TensorH1Compl g 0 k)‖ ^ 2 ≤
        ∑ p : tests × charts, (4 * C p.2) *
          ‖T p.2 p.1 (S : TensorH1Compl g 0 k)‖ ^ 2 := by
    let A := MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection
    let q (B : Tensor0SField ∞ k (I := I) (M := M)) (x : M) := (smoothTensorObservation g B S x) ^ 2
    have hq (B : Tensor0SField ∞ k (I := I) (M := M)) : Integrable (q B) μ := by
      have hb := (contMDiff_smoothTensorObservation g B S).continuous
      exact (hb.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hloc (B : tests) : (∫ x, q B x ∂μ) ≤
        ∑ i : charts, C i * ‖T i B (S : TensorH1Compl g 0 k)‖ ^ 2 := by
      apply (integral_le_sum_setIntegral_of_cover μ (fun i : charts => (U i : Set M))
        (fun i => (U i).isOpen.measurableSet) hcover (hq B) (fun _ => sq_nonneg _)).trans
      exact Finset.sum_le_sum fun i _ => htest i B S
    calc
      _ = ∫ x, normSq0S g x k (A x) ∂μ := by
        rw [← smoothToTensorH1Compl_apply, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
          ← real_inner_self_eq_norm_sq, UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def,
          tensorL2Inner]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => tensorInnerPointwise_zero_upper_eq_inner0S g k x
          (S.toCcTensor.toSection x) (S.toCcTensor.toSection x)
      _ ≤ ∫ x, 4 * ∑ B : tests, q B x ∂μ := by
        have hA := (contMDiff_inner0S g _ _ A.contMDiff A.contMDiff).continuous
        apply integral_mono
          (hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((integrable_finsetSum _ (fun (B : tests) _ => hq B)).const_mul 4)
        intro x
        have he := Finset.sum_coe_sort (s := tests) (f := fun B => q B x)
        exact (htests x (A x)).trans_eq (congrArg (4 * ·) he.symm)
      _ = 4 * ∑ B : tests, ∫ x, q B x ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ (fun (B : tests) _ => hq B)]
      _ ≤ 4 * ∑ B : tests, ∑ i : charts,
          C i * ‖T i B (S : TensorH1Compl g 0 k)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun B _ => hloc B)) (by norm_num)
      _ = _ := by simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  apply ContinuousLinearMap.isCompactOperator_of_finite_norm_sq_domination
    (TensorH1ComplToTensorL2 g 0 k) (fun p : tests × charts => T p.2 p.1)
    (fun p => 4 * C p.2) (fun p => mul_nonneg (by norm_num) (hC p.2))
    (fun p => hT p.2 p.1)
  intro u
  exact (denseRange_smoothToTensorH1Compl g 0 k).induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) hs

/-- The genuine ambient rough resolvent (including its nonalternating part) is compact. -/
theorem tensorResolventL2_covariant_isCompactOperator (g : SmoothRiemannianMetric I M) (k : ℕ) :
    IsCompactOperator (tensorResolventL2 g 0 k) :=
  (tensorH1ComplToTensorL2_covariant_isCompactOperator g k).comp_clm (tensorResolvent g 0 k)

end IndexTheory.Analysis

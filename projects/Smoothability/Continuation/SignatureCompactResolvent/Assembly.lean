import Continuation.SignatureLocalEnergy.Neighborhood
import Continuation.SignatureTensorObservation.FiniteObservations
import Continuation.SignatureAlternatingL2.TwoFormNorm
import Continuation.SignatureAlternatingH1.FormRange
import Continuation.SignaturePotentialResolvent.NativeResolvent
import Smoothability.Analysis.FiniteCompactDomination

/-! Rellich compactness for the original alternating two-form inclusion and its
shifted variational curvature resolvent. -/
noncomputable section
open Bundle Set MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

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
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- The original alternating two-form H¹-to-L² inclusion is compact. -/
theorem alternatingTensorInclusion_two_isCompactOperator (g : SmoothRiemannianMetric I M) :
    IsCompactOperator (alternatingTensorInclusion g 2) := by
  classical
  obtain ⟨tests, htests⟩ := exists_finset_twoFormMetric_observations g
  choose U hUa V C hC T hT htest using fun a : M =>
    exists_compact_twoForm_chart_tests g a BoundarylessManifold.isInteriorPoint
  obtain ⟨charts, hh⟩ := CompactSpace.elim_nhds_subcover (fun a => (U a : Set M))
    (fun a => (U a).isOpen.mem_nhds (hUa a))
  have hcover : (⋃ i : charts, (U i : Set M)) = univ := by
    simpa only [iUnion_subtype, Finset.mem_coe, top_eq_univ] using hh
  let μ := riemannianVolumeMeasure I M g
  let _ : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hs (α : DifferentialForm I M 2) :
      ‖alternatingTensorInclusion g 2 (smoothFormToAlternatingH1 g 2 α)‖ ^ 2 ≤
        ∑ p : tests × charts, (4 * C p.2) *
          ‖T p.2 p.1 (smoothFormToAlternatingH1 g 2 α)‖ ^ 2 := by
    let q (B : DifferentialForm I M 2) (x : M) :=
      ((twoFormMetricData g x).inner (α x) (B x)) ^ 2
    have hq (B : DifferentialForm I M 2) : Integrable (q B) μ := by
      have hb : Continuous (fun x => (twoFormMetricData g x).inner (α x) (B x)) :=
        (contMDiff_inner0S g _ _ (AlternatingSection.toMultilinearSection α).contMDiff
          (AlternatingSection.toMultilinearSection B).contMDiff).continuous
      exact (hb.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hloc (B : tests) : (∫ x, q B x ∂μ) ≤
        ∑ i : charts, C i * ‖T i B (smoothFormToAlternatingH1 g 2 α)‖ ^ 2 := by
      apply (integral_le_sum_setIntegral_of_cover μ (fun i : charts => (U i : Set M))
        (fun i => (U i).isOpen.measurableSet) hcover (hq B) (fun _ => sq_nonneg _)).trans
      exact Finset.sum_le_sum fun i _ => htest i B α
    calc
      _ = ∫ x, (twoFormMetricData g x).inner (α x) (α x) ∂μ := by
        rw [alternatingTensorInclusion_smoothFormToAlternatingH1, norm_sq_smoothFormToAlternatingL2]
      _ ≤ ∫ x, 4 * ∑ B : tests, q B x ∂μ := by
        apply integral_mono (integrable_twoFormMetric_self g α.contMDiff.continuous)
          ((integrable_finsetSum _ (fun (B : tests) _ => hq B)).const_mul 4)
        intro x
        have he := Finset.sum_coe_sort (s := tests) (f := fun B => q B x)
        exact (htests x (α x)).trans_eq (congrArg (4 * ·) he.symm)
      _ = 4 * ∑ B : tests, ∫ x, q B x ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ (fun (B : tests) _ => hq B)]
      _ ≤ 4 * ∑ B : tests, ∑ i : charts,
          C i * ‖T i B (smoothFormToAlternatingH1 g 2 α)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun B _ => hloc B)) (by norm_num)
      _ = _ := by simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  apply ContinuousLinearMap.isCompactOperator_of_finite_norm_sq_domination
    (alternatingTensorInclusion g 2) (fun p : tests × charts => T p.2 p.1)
    (fun p => 4 * C p.2) (fun p => mul_nonneg (by norm_num) (hC p.2))
    (fun p => hT p.2 p.1)
  intro u
  exact (smoothFormToAlternatingH1_denseRange g 2).induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) hs

/-- The original shifted curvature resolvent on alternating two-forms is compact. -/
theorem twoFormCurvatureShiftedResolvent_isCompactOperator (g : SmoothRiemannianMetric I M) :
    IsCompactOperator (twoFormCurvatureShiftedResolvent g) :=
  (alternatingTensorInclusion_two_isCompactOperator g).comp_clm (twoFormCurvatureShiftedSolution g)

end IndexTheory.Analysis

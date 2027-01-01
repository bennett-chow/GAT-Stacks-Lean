import Continuation.SignatureLocalEnergy.Restriction
import Continuation.SignatureAlternatingH1.FormRange
import Continuation.SignatureAlternatingL2.TwoFormNorm
import Smoothability.Topology.LinearChartDomains
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! Local compact tests for the actual alternating tensor H¹ range. -/
noncomputable section
open Bundle Set MeasureTheory TopologicalSpace TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [T2Space M] in
private theorem smoothTensorObservation_form (g : SmoothRiemannianMetric I M)
    (α B : DifferentialForm I M 2) (x : M) :
    smoothTensorObservation g (AlternatingSection.toMultilinearSection B)
      (⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 2) x =
      (twoFormMetricData g x).inner (α x) (B x) := by
  have h : MixedSection.toMultilinearSection ∞ (smoothFormToTensor g α).toSection =
      AlternatingSection.toMultilinearSection α :=
    MixedSection.toMultilinearSection_fromMultilinearSection ∞ _
  change inner0S g x 2 (MixedSection.toMultilinearSection ∞ (smoothFormToTensor g α).toSection x)
    (AlternatingSection.toMultilinearSection B x) = _
  rw [h]
  exact (twoFormMetricData_inner g x (α x) (B x)).symm

/-- Every interior base point has a neighborhood on which each fixed smooth two-form
observation is controlled by the norm of a compact map on the original alternating H¹ range.
The neighborhood and the measure comparison constant work for every test form. -/
theorem exists_compact_twoForm_chart_tests (g : SmoothRiemannianMetric I M) (a : M)
    (ha : I.IsInteriorPoint a) :
    ∃ U : Opens M, a ∈ U ∧ ∃ V : Opens E, ∃ C ≥ 0, ∀ B : DifferentialForm I M 2,
      ∃ T : (tensorH1AlternatingProjection g 2).range →L[ℝ]
        Lp ℝ 2 ((Module.finBasis ℝ E).addHaar.restrict V), IsCompactOperator T ∧
        ∀ α : DifferentialForm I M 2,
        (∫ x in (U : Set M), ((twoFormMetricData g x).inner (α x) (B x)) ^ 2
          ∂riemannianVolumeMeasure I M g) ≤ C * ‖T (smoothFormToAlternatingH1 g 2 α)‖ ^ 2 := by
  let χ := extChartAt I a
  let L := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨Ω,V,haV,_,hVc,hVO,hK,hKs,_,hInt,himage⟩ :=
    Smoothability.exists_nested_linear_chart_domains a ha (⊤ : Opens M) (by trivial) L
  let K := (χ.symm ∘ L.symm) '' closure (Ω : Set E)
  have hKsrc : K ⊆ χ.source := hKs
  have hKt : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, χ, extChartAt_source] using hKsrc
  have hImage : χ '' K = closure (Ω : Set E) := by
    change (fun z : E => z) '' (χ '' K) = closure (Ω : Set E) at himage
    simpa only [Set.image_id'] using himage
  have hΩ : (Ω : Set E) ⊆ χ '' K := hImage.symm ▸ subset_closure
  let U : Opens M := ⟨χ.source ∩ χ ⁻¹' (V : Set E), isOpen_extChartAt_preimage' a V.isOpen⟩
  have hUK : (U : Set M) ⊆ K := by
    intro x hx
    obtain ⟨z, hz, he⟩ := hΩ (hVO (subset_closure hx.2))
    exact χ.injOn (hKsrc hz) hx.1 he ▸ hz
  have hUV : χ '' (U : Set M) = (V : Set E) := by
    apply subset_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨z,hz,he⟩ := hΩ (hVO (subset_closure hy))
      refine ⟨z, ⟨hKsrc hz, ?_⟩, he⟩
      change χ z ∈ V
      rwa [he]
  obtain ⟨_, C, _, hC, hvol⟩ := exists_compact_chart_integral_comparison g a hK hKt
  refine ⟨U, ⟨mem_extChartAt_source a, haV⟩, V, C, hC, fun B => ?_⟩
  obtain ⟨T, hTc, hTest⟩ := exists_compact_smoothTensorObservation_restriction g
    (AlternatingSection.toMultilinearSection B) a hK hKt hInt Ω V hΩ hVc hVO
  let j := (tensorH1AlternatingProjection g 2).range.subtypeL
  refine ⟨T.comp j, hTc.comp_clm j, fun α => ?_⟩
  let S : SmoothCcTensorH1 g 0 2 := ⟨smoothFormToTensor g α⟩
  let f := smoothTensorObservation g (AlternatingSection.toMultilinearSection B) S
  have hv := (hvol U hUK U.isOpen.measurableSet (fun x => f x ^ 2)
    ((contMDiff_smoothTensorObservation g _ S).continuous.pow 2) (fun x => sq_nonneg (f x))).2
  change (∫ x in (U : Set M), f x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
    C * ∫ y in χ '' (U : Set M), f (χ.symm y) ^ 2 ∂(Module.finBasis ℝ E).addHaar at hv
  rw [hUV] at hv
  have hnorm : ‖T (S : TensorH1Compl g 0 2)‖ ^ 2 =
      ∫ y in (V : Set E), f (χ.symm y) ^ 2 ∂(Module.finBasis ℝ E).addHaar := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [hTest S] with y hy
    rw [hy, Real.norm_eq_abs, sq_abs]
    rfl
  have hf : (fun x => (twoFormMetricData g x).inner (α x) (B x)) = f :=
    funext fun x => (smoothTensorObservation_form g α B x).symm
  change (∫ x in (U : Set M), ((fun y => (twoFormMetricData g y).inner (α y) (B y)) x) ^ 2
    ∂riemannianVolumeMeasure I M g) ≤ C * ‖T (S : TensorH1Compl g 0 2)‖ ^ 2
  rw [hf, hnorm]
  exact hv

end IndexTheory.Analysis

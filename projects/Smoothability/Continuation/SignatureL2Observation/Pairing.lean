import Continuation.SignatureL2Observation.Value
import Continuation.SignatureTransposedResolvent.Transposed
import Continuation.DiracCurvatureIntegral.BochnerCoordinates

/-! Weighted chart representation of the original tensor L² pairing against a scalar test. -/

noncomputable section
open Bundle Set TopologicalSpace MeasureTheory TauCeti DifferentialGeometry
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
section SmoothTest

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

variable (g : SmoothRiemannianMetric I M) {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))

-- Smooth conversion follows the original degree-(0,k) metric identity used by
-- SignatureTransposedResolvent.Transposed for its smooth pairing.
private theorem smooth_pair_scalar_test (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (S : SmoothCcTensor g 0 k) :
    inner ℝ (S : TensorL2 0 k g) (SmoothCcTensor.toL2
      (smoothCovariantFieldToTensor g k (tensor0SFieldSmulByFun ∞ ψ hψ B))) =
    ∫ x, ψ x * smoothTensorObservation g B ⟨S⟩ x ∂riemannianVolumeMeasure I M g := by
  let A := MixedSection.toMultilinearSection ∞ S.toSection
  let R := tensor0SFieldSmulByFun ∞ ψ hψ B
  let T := smoothCovariantFieldToTensor g k R
  change inner ℝ (S : TensorL2 0 k g) (SmoothCcTensor.toL2 T) = _
  rw [SmoothCcTensor.toL2_apply, UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def,
    tensorL2Inner]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  calc
    _ = inner0S g x k (A x) (MixedSection.toMultilinearSection ∞ T.toSection x) :=
      tensorInnerPointwise_zero_upper_eq_inner0S g k x (S.toSection x) (T.toSection x)
    _ = _ := by
      have hT : MixedSection.toMultilinearSection ∞ T.toSection = R :=
        MixedSection.toMultilinearSection_fromMultilinearSection ∞ _
      rw [hT]
      change (tensor0SMetricData g x k).flat (A x) (ψ x • B x) =
        ψ x * ((tensor0SMetricData g x k).flat (A x) (B x))
      exact ((tensor0SMetricData g x k).flat (A x)).map_smul (ψ x) (B x)

end SmoothTest

variable (g : SmoothRiemannianMetric I M) {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))
  (a : M) {K : Set M} (hK : IsCompact K)
  (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
  (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)

include hK ha hΩ in
omit [T2Space M] [CompactSpace M] in
private theorem memLp_density_test (ψ : M → ℝ) (hψ : Continuous ψ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    MemLp (fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y) *
      ψ ((extChartAt I a).symm y)) 2 ((Module.finBasis ℝ E).addHaar.restrict Ω) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  let _ : IsContMDiffRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let χ := extChartAt I a
  let ν := (Module.finBasis ℝ E).addHaar
  have hs : K ⊆ χ.source := by
    simpa only [χ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using ha
  have hJ := hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hs)
  have ht : χ '' K ⊆ χ.target := image_subset_iff.mpr (χ.mapsTo.mono_left hs)
  have hi : MapsTo χ.symm (χ '' K) K := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [χ.left_inv (hs hx)]
  have hc : ContinuousOn (fun y => chartVolumeDensity (I := I) a (χ.symm y) * ψ (χ.symm y))
      (χ '' K) := (((contMDiffOn_chartVolumeDensity (I := I) (n := 0) a).continuousOn.mono ha).mul
    hψ.continuousOn).comp ((continuousOn_extChartAt_symm (I := I) a).mono ht) hi
  have hLp : MemLp _ 2 (ν.restrict (χ '' K)) :=
    (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable hJ.isClosed.measurableSet)).mpr
      ((hc.norm.pow 2).integrableOn_compact hJ)
  exact hLp.mono_measure (Measure.restrict_mono_set ν hΩ)

/-- For an actual scalar supported in the chart patch, the native L² pairing with its
scalar multiple of the test field is the original Haar integral with metric volume density. -/
theorem tensorL2_inner_scalar_test_eq_chartIntegral
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hsupp : tsupport ψ ⊆
      (extChartAt I a).source ∩ (extChartAt I a) ⁻¹' (Ω : Set E)) (u : TensorL2 0 k g) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let V := tensorL2ChartObservation g B a hK ha Ω hΩ
    let w := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y) *
      ψ ((extChartAt I a).symm y) * V u y
    Integrable w ((Module.finBasis ℝ E).addHaar.restrict Ω) ∧
      inner ℝ u (SmoothCcTensor.toL2
        (smoothCovariantFieldToTensor g k (tensor0SFieldSmulByFun ∞ ψ hψ B))) =
          ∫ y in (Ω : Set E), w y ∂(Module.finBasis ℝ E).addHaar := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let χ := extChartAt I a
  let ν := (Module.finBasis ℝ E).addHaar
  let μ := ν.restrict (Ω : Set E)
  let V := tensorL2ChartObservation g B a hK ha Ω hΩ
  let q := fun y => chartVolumeDensity (I := I) a (χ.symm y) * ψ (χ.symm y)
  have hq : MemLp q 2 μ := memLp_density_test g a hK ha Ω hΩ ψ hψ.continuous
  let Q := hq.toLp q
  let Z := SmoothCcTensor.toL2
    (smoothCovariantFieldToTensor g k (tensor0SFieldSmulByFun ∞ ψ hψ B))
  have hpoint (v : TensorL2 0 k g) :
      (fun y => inner ℝ (Q y) (V v y)) =ᵐ[μ] (fun y => q y * V v y) := by
    filter_upwards [hq.coeFn_toLp] with y hy
    change inner ℝ (hq.toLp q y) (V v y) = q y * V v y
    rw [Real.inner_apply, hy]
  have hpair (v : TensorL2 0 k g) : inner ℝ Q (V v) = ∫ y, q y * V v y ∂μ :=
    (MeasureTheory.L2.inner_def Q (V v)).trans (integral_congr_ae (hpoint v))
  have hsem (S : SmoothCcTensor g 0 k) : inner ℝ (S : TensorL2 0 k g) Z =
      inner ℝ Q (V (S : TensorL2 0 k g)) := by
    let t := χ.source ∩ χ ⁻¹' (Ω : Set E)
    have ht : IsOpen t := (continuousOn_extChartAt (I := I) a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) Ω.isOpen
    have hsrc : t ⊆ (chartAt H a).source := by
      simpa only [t, χ, extChartAt_source] using (inter_subset_left :
        χ.source ∩ χ ⁻¹' (Ω : Set E) ⊆ χ.source)
    have hks : K ⊆ χ.source := by
      simpa only [χ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using ha
    have him : χ '' t = (Ω : Set E) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx.2
      · intro hy
        obtain ⟨x, hx, rfl⟩ := hΩ hy
        exact ⟨x, ⟨hks hx, hy⟩, rfl⟩
    let f := smoothTensorObservation g B ⟨S⟩
    let H := fun x => ψ x * f x
    have hex : (∫ x, H x ∂riemannianVolumeMeasure I M g) =
        ∫ x in t, H x ∂riemannianVolumeMeasure I M g := by
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
      intro x hx
      have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))
      exact mul_eq_zero_of_left hz _
    rw [hpair]
    change inner ℝ (S : TensorL2 0 k g) (SmoothCcTensor.toL2 _) = _
    rw [smooth_pair_scalar_test, hex, riemannianVolumeMeasure_eq_riemannianVolume,
      setIntegral_riemannianVolume_of_subset hsrc ht.measurableSet, him]
    apply integral_congr_ae
    filter_upwards [tensorL2ChartObservation_coe g B a hK ha Ω hΩ S] with y hy
    change chartVolumeDensity (I := I) a (χ.symm y) • (ψ (χ.symm y) * f (χ.symm y)) =
      q y * V (S : TensorL2 0 k g) y
    rw [show V (S : TensorL2 0 k g) y = f (χ.symm y) from hy, smul_eq_mul, ← mul_assoc]
  have he (v : TensorL2 0 k g) : inner ℝ v Z = inner ℝ Q (V v) := by
    induction v using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_id.inner continuous_const) (continuous_const.inner V.continuous)
    | ih S => exact hsem S
  exact ⟨(MeasureTheory.L2.integrable_inner (𝕜 := ℝ) Q (V u)).congr (hpoint u),
    (he u).trans (hpair u)⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

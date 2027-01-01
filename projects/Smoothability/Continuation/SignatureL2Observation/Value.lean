import Continuation.SignatureWeakFirst.WeakFirst

/-! Scalar chart observations of the original completed covariant tensor L² space. -/

noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff RealInnerProductSpace ENNReal Distributions

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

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

variable (g : SmoothRiemannianMetric I M) {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))
  (a : M) {K : Set M} (hK : IsCompact K) (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
  (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)

private theorem exists_smooth_observation_l2_bound :
    ∃ L ≥ 0, ∀ S : SmoothCcTensor g 0 k,
      (∫ x, ‖smoothTensorObservation g B ⟨S⟩ x‖ ^ 2 ∂riemannianVolumeMeasure I M g) ≤
        L * ‖S‖ ^ 2 := by
  let qB (x : M) := normSq0S g x k (B x)
  have hB : Continuous qB := (contMDiff_inner0S g _ _ B.contMDiff B.contMDiff).continuous
  obtain ⟨b, hb⟩ := (isCompact_range hB).bddAbove
  let L := max b 0
  have hL : 0 ≤ L := le_max_right _ _
  let vol := riemannianVolumeMeasure I M g
  let _ : IsLocallyFiniteMeasure vol := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  refine ⟨L, hL, fun S => ?_⟩
  let A := MixedSection.toMultilinearSection ∞ S.toSection
  let f := smoothTensorObservation g B ⟨S⟩
  let q (x : M) := normSq0S g x k (A x)
  have hq : Continuous q := (contMDiff_inner0S g _ _ A.contMDiff A.contMDiff).continuous
  have hf : Continuous f := (contMDiff_smoothTensorObservation g B ⟨S⟩).continuous
  have hfi : Integrable (fun x => ‖f x‖ ^ 2) vol :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hqi : Integrable q vol :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hqnorm : (∫ x, q x ∂vol) = ‖S‖ ^ 2 := by
    rw [SmoothCcTensor.norm_sq_eq_inner_self, tensorL2Inner]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x =>
      (tensorInnerPointwise_zero_upper_eq_inner0S g k x (S.toSection x) (S.toSection x)).symm
  have hcs (x : M) : ‖f x‖ ^ 2 ≤ L * q x := by
    rw [Real.norm_eq_abs, sq_abs, mul_comm L]
    exact (inner0S_sq_le_mul g x k (A x) (B x)).trans
      (mul_le_mul_of_nonneg_left ((hb (mem_range_self x)).trans (le_max_left _ _))
        (normSq0S_nonneg g x k (A x)))
  calc
    _ ≤ ∫ x, L * q x ∂vol := integral_mono hfi (hqi.const_mul L) hcs
    _ = _ := by rw [integral_const_mul, hqnorm]

include hK ha hΩ in
private theorem exists_tensorL2ChartObservation :
    let μ := (Module.finBasis ℝ E).addHaar.restrict Ω
    ∃ T : TensorL2 0 k g →L[ℝ] Lp ℝ 2 μ, ∀ S : SmoothCcTensor g 0 k,
      T (S : TensorL2 0 k g) =ᵐ[μ] smoothTensorObservation g B ⟨S⟩ ∘ (extChartAt I a).symm := by
  let χ := extChartAt I a
  let ν := (Module.finBasis ℝ E).addHaar
  let μ := ν.restrict (Ω : Set E)
  let D : SmoothCcTensor g 0 k →ₗ[ℝ] (E → ℝ) :=
    { toFun S := smoothTensorObservation g B ⟨S⟩ ∘ χ.symm
      map_add' S R := funext fun y =>
        congrFun ((smoothTensorObservation g B).map_add ⟨S⟩ ⟨R⟩) (χ.symm y)
      map_smul' c S := funext fun y =>
        congrFun ((smoothTensorObservation g B).map_smul c ⟨S⟩) (χ.symm y) }
  have hsrc : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have hJ := hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hsrc)
  have ht : χ '' K ⊆ χ.target := image_subset_iff.mpr (χ.mapsTo.mono_left hsrc)
  have hmem (S : SmoothCcTensor g 0 k) : MemLp (D S) 2 (ν.restrict (χ '' K)) := by
    have hc : ContinuousOn (D S) (χ '' K) :=
      ((contMDiff_smoothTensorObservation g B ⟨S⟩).continuous.comp_continuousOn
        (continuousOn_extChartAt_symm a)).mono ht
    apply (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable hJ.isClosed.measurableSet)).mpr
    exact (hc.norm.pow 2).integrableOn_compact hJ
  have hmemΩ (S : SmoothCcTensor g 0 k) : MemLp (D S) 2 μ :=
    (hmem S).mono_measure (Measure.restrict_mono_set ν hΩ)
  let P : SmoothCcTensor g 0 k →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun S := (hmemΩ S).toLp (D S)
      map_add' S R := by simpa only [D.map_add] using (hmemΩ S).toLp_add (hmemΩ R)
      map_smul' c S := by
        simpa only [D.map_smul, RingHom.id_apply] using (hmemΩ S).toLp_const_smul c }
  obtain ⟨L, hL, hglobal⟩ := exists_smooth_observation_l2_bound g B
  obtain ⟨m, _, hm, _, hvol⟩ := exists_compact_chart_integral_comparison g a hK ha
  let C := L / m
  have hC : 0 ≤ C := div_nonneg hL hm.le
  let vol := riemannianVolumeMeasure I M g
  let _ : IsLocallyFiniteMeasure vol := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hnorm (S : SmoothCcTensor g 0 k) : ‖P S‖ ≤ Real.sqrt C * ‖S‖ := by
    let f := smoothTensorObservation g B ⟨S⟩
    have hf : Continuous f := (contMDiff_smoothTensorObservation g B ⟨S⟩).continuous
    have hfi : Integrable (fun x => ‖f x‖ ^ 2) vol :=
      (hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hbound : m * (∫ y in χ '' K, ‖D S y‖ ^ 2 ∂ν) ≤ L * ‖S‖ ^ 2 := calc
      _ ≤ ∫ x in K, ‖f x‖ ^ 2 ∂vol :=
        (hvol K Subset.rfl hK.isClosed.measurableSet _ (hf.norm.pow 2) (fun _ => sq_nonneg _)).1
      _ ≤ ∫ x, ‖f x‖ ^ 2 ∂vol := setIntegral_le_integral hfi (.of_forall (fun _ => sq_nonneg _))
      _ ≤ L * ‖S‖ ^ 2 := hglobal S
    have hmΩ : (∫ y in (Ω : Set E), ‖D S y‖ ^ 2 ∂ν) ≤ ∫ y in χ '' K, ‖D S y‖ ^ 2 ∂ν :=
      setIntegral_mono_set ((hmem S).integrable_norm_pow (by decide : 2 ≠ 0))
        (.of_forall (fun _ => sq_nonneg _)) (.of_forall hΩ)
    have hs : ‖P S‖ ^ 2 ≤ C * ‖S‖ ^ 2 := by
      change ‖(hmemΩ S).toLp (D S)‖ ^ 2 ≤ L / m * ‖S‖ ^ 2
      rw [(hmemΩ S).norm_toLp_sq_integral, div_mul_eq_mul_div₀, le_div_iff₀ hm, mul_comm _ m]
      exact (mul_le_mul_of_nonneg_left hmΩ hm.le).trans hbound
    nlinarith [Real.sq_sqrt hC, norm_nonneg (P S), Real.sqrt_nonneg C, norm_nonneg S,
      mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg S)]
  let T := (P.mkContinuous (Real.sqrt C) hnorm).fromCompletion
  refine ⟨T, fun S => ?_⟩
  have he : T (S : TensorL2 0 k g) = P S := ContinuousLinearMap.fromCompletion_apply_coe _ S
  rw [he]
  exact (hmemΩ S).coeFn_toLp

/-- Pair a native L² tensor against a fixed smooth covariant test in the metric, then
read the resulting scalar in the original chart with its basis Haar measure. -/
def tensorL2ChartObservation :
    TensorL2 0 k g →L[ℝ] Lp ℝ 2 ((Module.finBasis ℝ E).addHaar.restrict Ω) :=
  (exists_tensorL2ChartObservation g B a hK ha Ω hΩ).choose

theorem tensorL2ChartObservation_coe (S : SmoothCcTensor g 0 k) :
    tensorL2ChartObservation g B a hK ha Ω hΩ (S : TensorL2 0 k g)
      =ᵐ[(Module.finBasis ℝ E).addHaar.restrict Ω]
        smoothTensorObservation g B ⟨S⟩ ∘ (extChartAt I a).symm :=
  (exists_tensorL2ChartObservation g B a hK ha Ω hΩ).choose_spec S

/-- The value map of any weak-first construction satisfying the smooth observation law
is the native L² observation composed with the original H¹-to-L² inclusion. -/
theorem tensorL2ChartObservation_comp_inclusion_eq
    (A : TensorH1Compl g 0 k →L[ℝ] Lp ℝ 2 ((Module.finBasis ℝ E).addHaar.restrict Ω))
    (hA : ∀ S : SmoothCcTensorH1 g 0 k, A (S : TensorH1Compl g 0 k)
      =ᵐ[(Module.finBasis ℝ E).addHaar.restrict Ω]
        smoothTensorObservation g B S ∘ (extChartAt I a).symm) :
    (tensorL2ChartObservation g B a hK ha Ω hΩ).comp (TensorH1ComplToTensorL2 g 0 k) = A := by
  apply ContinuousLinearMap.ext
  intro u
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((tensorL2ChartObservation g B a hK ha Ω hΩ).continuous.comp
        (TensorH1ComplToTensorL2 g 0 k).continuous) A.continuous
  | ih S =>
    rw [ContinuousLinearMap.comp_apply, ← smoothToTensorH1Compl_apply g 0 k S,
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, smoothToTensorH1Compl_apply]
    exact Lp.ext ((tensorL2ChartObservation_coe g B a hK ha Ω hΩ S.toCcTensor).trans (hA S).symm)

/-- The actual value of an embedded H¹ tensor admits the weak chart derivative constructed
on the same patch; its directional derivatives satisfy the original test equation. -/
theorem exists_weak_first_tensorL2ChartObservation (hi : ∀ x ∈ K, I.IsInteriorPoint x) :
    let μ := (Module.finBasis ℝ E).addHaar
    let V := (tensorL2ChartObservation g B a hK ha Ω hΩ).comp (TensorH1ComplToTensorL2 g 0 k)
    ∃ G : TensorH1Compl g 0 k →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω),
      (∀ S : SmoothCcTensorH1 g 0 k, G (S : TensorH1Compl g 0 k) =ᵐ[μ.restrict Ω]
        fderiv ℝ (smoothTensorObservation g B S ∘ (extChartAt I a).symm)) ∧
      (∀ u, HasWeakFDerivOn μ Ω (V u) (G u)) ∧
      ∀ v : E, ∀ u : TensorH1Compl g 0 k, ∀ φ : 𝓓(Ω, ℝ),
        (∫ y, lineDeriv ℝ (φ : E → ℝ) y v * V u y ∂μ) =
          -(∫ y, φ y * (((ContinuousLinearMap.apply ℝ ℝ v).compLpL 2
            (μ.restrict Ω)) (G u)) y ∂μ) := by
  obtain ⟨A, G, hAG, hweak, hline⟩ :=
    exists_weak_first_smoothTensorObservation_restriction g B a hK ha hi Ω hΩ
  have he := tensorL2ChartObservation_comp_inclusion_eq g B a hK ha Ω hΩ A (fun S => (hAG S).1)
  dsimp only
  rw [he]
  exact ⟨G, fun S => (hAG S).2, hweak, hline⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

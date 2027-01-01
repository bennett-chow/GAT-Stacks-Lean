import Continuation.SignatureL2Observation.Value
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Global scalar observation on native Riemannian volume. -/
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
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

variable (g : SmoothRiemannianMetric I M) {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))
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


/-- The global tensor pairing is a bounded map on the true completion, normalized on its core. -/
theorem exists_tensorL2VolumeObservation :
    let μ := riemannianVolumeMeasure I M g
    ∃ T : TensorL2 0 k g →L[ℝ] Lp ℝ 2 μ, ∀ S : SmoothCcTensor g 0 k,
      T (S : TensorL2 0 k g) =ᵐ[μ] smoothTensorObservation g B ⟨S⟩ := by
  let μ := riemannianVolumeMeasure I M g
  let _ : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let D : SmoothCcTensor g 0 k →ₗ[ℝ] (M → ℝ) :=
    { toFun S := smoothTensorObservation g B ⟨S⟩
      map_add' S R := (smoothTensorObservation g B).map_add ⟨S⟩ ⟨R⟩
      map_smul' c S := (smoothTensorObservation g B).map_smul c ⟨S⟩ }
  have hm (S : SmoothCcTensor g 0 k) : MemLp (D S) 2 μ := by
    have hc : Continuous (D S) := (contMDiff_smoothTensorObservation g B ⟨S⟩).continuous
    exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let P : SmoothCcTensor g 0 k →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun S := (hm S).toLp (D S)
      map_add' S R := by simpa only [D.map_add] using (hm S).toLp_add (hm R)
      map_smul' c S := by
        simpa only [D.map_smul, RingHom.id_apply] using (hm S).toLp_const_smul c }
  obtain ⟨C, hC, hbound⟩ := exists_smooth_observation_l2_bound g B
  have hnorm (S : SmoothCcTensor g 0 k) : ‖P S‖ ≤ Real.sqrt C * ‖S‖ := by
    have hs : ‖P S‖ ^ 2 ≤ C * ‖S‖ ^ 2 := by
      change ‖(hm S).toLp (D S)‖ ^ 2 ≤ _
      rw [(hm S).norm_toLp_sq_integral]
      exact hbound S
    nlinarith [Real.sq_sqrt hC, norm_nonneg (P S), Real.sqrt_nonneg C, norm_nonneg S,
      mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg S)]
  let T := (P.mkContinuous (Real.sqrt C) hnorm).fromCompletion
  refine ⟨T, fun S => ?_⟩
  have he : T (S : TensorL2 0 k g) = P S := ContinuousLinearMap.fromCompletion_apply_coe _ S
  rw [he]
  exact (hm S).coeFn_toLp

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

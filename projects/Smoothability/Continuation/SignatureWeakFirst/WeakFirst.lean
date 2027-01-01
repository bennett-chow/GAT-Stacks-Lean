import Continuation.SignatureLocalEnergy.Restriction

/-! # Weak first chart derivatives of observations of completed covariant tensors -/

noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal Distributions

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

section EnergyExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Extend the value and genuine first derivative together in the closed weak-derivative
graph. The graph construction itself only uses the original normed model. -/
private theorem exists_weak_first_of_energy_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) (f : X →ₗ[ℝ] (E → ℝ))
    (hdiff : ∀ x : X, ∀ y ∈ (Ω : Set E), DifferentiableAt ℝ (f x) y)
    (hf : ∀ x : X, MemLp (f x) 2 (μ.restrict Ω))
    (hd : ∀ x : X, MemLp (fderiv ℝ (f x)) 2 (μ.restrict Ω))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x : X,
      (∫ y in (Ω : Set E), ‖f x y‖ ^ 2 + ‖fderiv ℝ (f x) y‖ ^ 2 ∂μ)
        ≤ C * ‖x‖ ^ 2) :
    ∃ (A : UniformSpace.Completion X →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
      (D : UniformSpace.Completion X →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)),
      (∀ x : X, (A (x : UniformSpace.Completion X) =ᵐ[μ.restrict Ω] f x) ∧
        (D (x : UniformSpace.Completion X) =ᵐ[μ.restrict Ω] fderiv ℝ (f x))) ∧
      ∀ x, HasWeakFDerivOn μ Ω (A x) (D x) := by
  let base := ContinuousLinearMap.id ℝ (Lp ℝ 2 (μ.restrict Ω))
  have hw (x : X) :
      HasWeakFDerivOn μ Ω ((hf x).toLp (f x)) ((hd x).toLp (fderiv ℝ (f x))) := by
    have h := hasWeakFDerivOn_of_differentiableOn
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hf x).locallyIntegrable (by norm_num)))
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hd x).locallyIntegrable (by norm_num)))
      (hdiff x)
    exact (h.congr_ae (hf x).coeFn_toLp.symm).congr_ae_deriv (hd x).coeFn_toLp.symm
  let G (x : X) : WeakDerivStep μ Ω 2 base :=
    WeakDerivStep.mk base ((hf x).toLp (f x)) ((hd x).toLp (fderiv ℝ (f x))) (hw x)
  have hprev (x : X) : WeakDerivStep.prev base (G x) = (hf x).toLp (f x) :=
    WeakDerivStep.prev_mk _ _ _ _
  have hderiv (x : X) : WeakDerivStep.weakFDeriv base (G x) = (hd x).toLp (fderiv ℝ (f x)) :=
    WeakDerivStep.weakFDeriv_mk _ _ _ _
  let T : X →ₗ[ℝ] WeakDerivStep μ Ω 2 base :=
    { toFun := G
      map_add' := by
        intro x y
        apply WeakDerivStep.ext
        rw [← WeakDerivStep.prevL_apply base (G x + G y), map_add]
        simp only [WeakDerivStep.prevL_apply, hprev]
        simpa only [f.map_add] using (hf x).toLp_add (hf y)
      map_smul' := by
        intro r x
        apply WeakDerivStep.ext
        rw [RingHom.id_apply, ← WeakDerivStep.prevL_apply base (r • G x), map_smul]
        simp only [WeakDerivStep.prevL_apply, hprev]
        simpa only [f.map_smul] using (hf x).toLp_const_smul r }
  have hnorm (x : X) : ‖T x‖ ≤ Real.sqrt C * ‖x‖ := by
    have hsq : ‖T x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
      rw [WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq base]
      change ‖WeakDerivStep.prev base (G x)‖ ^ 2 +
        ‖WeakDerivStep.weakFDeriv base (G x)‖ ^ 2 ≤ _
      rw [hprev, hderiv, (hf x).norm_toLp_sq_integral, (hd x).norm_toLp_sq_integral,
        ← integral_add ((hf x).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
          ((hd x).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))]
      exact hbound x
    nlinarith [Real.sq_sqrt hC, norm_nonneg (T x), Real.sqrt_nonneg C,
      norm_nonneg x, mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x)]
  let L := (T.mkContinuous (Real.sqrt C) hnorm).fromCompletion
  refine ⟨(WeakDerivStep.prevL base).comp L, (WeakDerivStep.weakFDerivL base).comp L, ?_, ?_⟩
  · intro x
    have hL : L (x : UniformSpace.Completion X) = G x :=
      ContinuousLinearMap.fromCompletion_apply_coe _ x
    change (WeakDerivStep.prev base (L (x : UniformSpace.Completion X)) =ᵐ[μ.restrict Ω] f x) ∧
      (WeakDerivStep.weakFDeriv base (L (x : UniformSpace.Completion X)) =ᵐ[μ.restrict Ω]
        fderiv ℝ (f x))
    rw [hL, hprev, hderiv]
    exact ⟨(hf x).coeFn_toLp, (hd x).coeFn_toLp⟩
  · intro x
    exact WeakDerivStep.hasWeakFDerivOn_base_prev base (L x)

end EnergyExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The scalar observation against a fixed smooth covariant tensor and its first chart
derivative extend to the original H¹ completion. On the original chart and Haar measure
the scalar L² derivative in each direction satisfies the test-function identity. -/
theorem exists_weak_first_smoothTensorObservation_restriction (g : SmoothRiemannianMetric I M)
    {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M)) (a : M) {K : Set M}
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (hi : ∀ x ∈ K, I.IsInteriorPoint x) (Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) :
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ (A : TensorH1Compl g 0 k →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
      (G : TensorH1Compl g 0 k →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)),
      (∀ S : SmoothCcTensorH1 g 0 k,
        let f := smoothTensorObservation g B S ∘ (extChartAt I a).symm
        (A (S : TensorH1Compl g 0 k) =ᵐ[μ.restrict Ω] f) ∧
          (G (S : TensorH1Compl g 0 k) =ᵐ[μ.restrict Ω] fderiv ℝ f)) ∧
      (∀ u, HasWeakFDerivOn μ Ω (A u) (G u)) ∧
      ∀ v : E,
        let P := ((ContinuousLinearMap.apply ℝ ℝ v).compLpL 2 (μ.restrict Ω)).comp G
        ∀ u : TensorH1Compl g 0 k, ∀ φ : 𝓓(Ω, ℝ),
          (∫ y, lineDeriv ℝ (φ : E → ℝ) y v * (A u) y ∂μ) =
            -(∫ y, φ y * (P u) y ∂μ) := by
  let μ := (Module.finBasis ℝ E).addHaar
  let χ := extChartAt I a
  let D : SmoothCcTensorH1 g 0 k →ₗ[ℝ] (E → ℝ) :=
    { toFun S := smoothTensorObservation g B S ∘ χ.symm
      map_add' S U := funext fun y =>
        congrFun ((smoothTensorObservation g B).map_add S U) (χ.symm y)
      map_smul' r S := funext fun y =>
        congrFun ((smoothTensorObservation g B).map_smul r S) (χ.symm y) }
  have hs : K ⊆ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using ha
  have hmem (S : SmoothCcTensorH1 g 0 k) :
      MemLp (D S) 2 (μ.restrict (χ '' K)) ∧ MemLp (fderiv ℝ (D S)) 2 (μ.restrict (χ '' K)) :=
    Smoothability.memLp_two_scalar_comp_inverse_chart a hK hs hi _
      (contMDiff_smoothTensorObservation g B S)
  obtain ⟨C, hC, hbound⟩ := exists_smoothTensorObservation_chart_energy_bound g B a hK ha hi
  have hμ : μ.restrict (Ω : Set E) ≤ μ.restrict (χ '' K) := Measure.restrict_mono_set μ hΩ
  have hgraph :
      ∃ (A : TensorH1Compl g 0 k →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
        (G : TensorH1Compl g 0 k →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)),
        (∀ S : SmoothCcTensorH1 g 0 k, (A (S : TensorH1Compl g 0 k) =ᵐ[μ.restrict Ω] D S) ∧
          (G (S : TensorH1Compl g 0 k) =ᵐ[μ.restrict Ω] fderiv ℝ (D S))) ∧
        ∀ u, HasWeakFDerivOn μ Ω (A u) (G u) := by
    apply exists_weak_first_of_energy_bound μ Ω D (C := C) (hC := hC)
    · intro S y hy
      obtain ⟨x, hx, rfl⟩ := hΩ hy
      have h := (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
        (chart_mem_atlas H a) (hs hx)).mp (hi x hx)
      exact (Smoothability.contDiffAt_scalar_comp_inverse_chart a _
        (contMDiff_smoothTensorObservation g B S) _ h).differentiableAt (by simp)
    · exact fun S => (hmem S).1.mono_measure hμ
    · exact fun S => (hmem S).2.mono_measure hμ
    · intro S
      have hv := (hmem S).1.integrable_norm_pow (by decide : 2 ≠ 0)
      have hd := (hmem S).2.integrable_norm_pow (by decide : 2 ≠ 0)
      apply le_trans _ (hbound S)
      apply setIntegral_mono_set (hv.add hd)
      · exact Filter.Eventually.of_forall fun y => add_nonneg (sq_nonneg _) (sq_nonneg _)
      · exact Filter.Eventually.of_forall hΩ
  obtain ⟨A, G, hAG, hweak⟩ := hgraph
  refine ⟨A, G, hAG, hweak, ?_⟩
  intro v
  dsimp only
  intro u φ
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  let P := (ev.compLpL 2 (μ.restrict Ω)).comp G
  have he : P u =ᵐ[μ.restrict Ω] fun y => (G u) y v := ev.coeFn_compLpL (G u)
  have hw := ((hweak u).hasWeakLineDerivOn v).congr_ae_deriv he.symm
  simpa only [smul_eq_mul] using hw.integral_lineDeriv_smul_eq_neg_integral_smul φ

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

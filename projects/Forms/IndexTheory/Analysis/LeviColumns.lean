import IndexTheory.Analysis.KernelOperatorBCF
import IndexTheory.Analysis.VolterraParametrix

/-!
# Columns of the Levi correction as Duhamel integrals

For a parametrix `Q` with error `R` (`Volterra.ParametrixHyp`), with `S` the Volterra series of `R`
and `E = levi Q R`:

* `volterra_col`: the columns `c_s = S_s(·, y) b` solve `c_t = −r_t − ∫₀ᵗ R_{t−s} c_s ds` in
  `X →ᵇ V`, where `r_t = R_t(·, y) b` and `R_τ` acts as a kernel operator;
* `levi_col_eq`: `E_t(x, y) b = (q_t + ∫₀ᵗ Q_{t−s} c_s ds)(x)` with `q_t = Q_t(·, y) b`;
* `hasDerivAt_kcolL_kernelHat`, `opHat_sub`: the strong time derivative of a column, and linearity of
  the operator family in the kernel.
These are the inputs `hvolt`, `hcol`, `hqd` of `HeatSymmetry.hyp_of_levi`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace IndexTheory

namespace KernelBCF

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [FiniteDimensional ℝ V] in
theorem norm_kcol_le (k : X × X →ᵇ (V →L[ℝ] V)) (y : X) (b : V) :
    ‖kcol k y b‖ ≤ ‖b‖ * ‖k‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  rw [kcol_apply]
  exact ((k (x, y)).le_opNorm b).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (k.norm_coe_le_norm _) (norm_nonneg _))

/-- `k ↦ k(·, y) b` as a bounded linear map. -/
def kcolL (y : X) (b : V) : (X × X →ᵇ (V →L[ℝ] V)) →L[ℝ] (X →ᵇ V) :=
  LinearMap.mkContinuous
    { toFun := fun k => kcol k y b
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    ‖b‖ (fun k => norm_kcol_le k y b)

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [FiniteDimensional ℝ V] in
theorem kcolL_apply (y : X) (b : V) (k : X × X →ᵇ (V →L[ℝ] V)) (x : X) :
    kcolL y b k x = k (x, y) b := rfl

variable {Q R : ℝ → X → X → (V →L[ℝ] V)} {T A a β : ℝ}

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The strong time derivative of a column `τ ↦ K_τ(·, y) b`. -/
theorem hasDerivAt_kcolL_kernelHat {K K' : ℝ → X → X → (V →L[ℝ] V)}
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hK' : ContinuousOn (fun q : ℝ × X × X => K' q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hd : ∀ τ ∈ Ioo 0 T, ∀ x z, HasDerivAt (fun τ => K τ x z) (K' τ x z) τ) (y : X) (b : V)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo 0 T) :
    HasDerivAt (fun τ => kcolL y b (Volterra.kernelHat K hK τ))
      (kcolL y b (Volterra.kernelHat K' hK' τ₀)) τ₀ := by
  refine GraphDuhamel.hasDerivAt_of_eval (𝔅 := X →ᵇ V) (W := V)
    (fun x => BoundedContinuousFunction.evalCLM ℝ x)
    (fun _ hv => BoundedContinuousFunction.ext fun x => hv x)
    ((kcolL y b).continuous.comp_continuousOn
      ((continuousOn_kernelHat hK').mono fun _ (h : _ ∈ Ioo (0 : ℝ) T) => h.1))
    (fun x τ hτ => ?_) hτ₀
  have h1 : HasDerivAt (fun r => K r x y b) (K' τ x y b) τ :=
    (ContinuousLinearMap.apply ℝ V b).hasFDerivAt.comp_hasDerivAt τ (hd τ hτ x y)
  have e1 : (fun r => BoundedContinuousFunction.evalCLM ℝ x
      (kcolL y b (Volterra.kernelHat K hK r))) =ᶠ[𝓝 τ] fun r => K r x y b := by
    filter_upwards [Ioi_mem_nhds hτ.1] with r hr
    rw [BoundedContinuousFunction.evalCLM_apply, kcolL_apply, Volterra.kernelHat_apply hr]
  have e2 : BoundedContinuousFunction.evalCLM ℝ x
      ((⇑(kcolL y b) ∘ Volterra.kernelHat K' hK') τ) = K' τ x y b := by
    rw [Function.comp_apply, BoundedContinuousFunction.evalCLM_apply, kcolL_apply,
      Volterra.kernelHat_apply hτ.1]
  rw [e2]
  exact h1.congr_of_eventuallyEq e1

omit [FiniteDimensional ℝ V] in
/-- The operator family is additive in the kernel (for positive times). -/
theorem opHat_sub {K₁ K₂ : ℝ → X → X → (V →L[ℝ] V)}
    (h₁ : ContinuousOn (fun q : ℝ × X × X => K₁ q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (h₂ : ContinuousOn (fun q : ℝ × X × X => K₂ q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {τ : ℝ} (hτ : 0 < τ) (g : X →ᵇ V) :
    opHat μ (fun t x z => K₁ t x z - K₂ t x z) (h₁.sub h₂) τ g =
      opHat μ K₁ h₁ τ g - opHat μ K₂ h₂ τ g := by
  refine BoundedContinuousFunction.ext fun x => ?_
  have hz : ∀ {K : ℝ → X → X → (V →L[ℝ] V)},
      ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) →
      Integrable (fun z => K τ x z (g z)) μ := fun {K} hK =>
    integrable_of_continuous' μ ((hK.comp_continuous (f := fun z : X => ((τ, x, z) : ℝ × X × X))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun _ => ⟨hτ, mem_univ _⟩)).clm_apply g.continuous)
  rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, opHat_apply μ _ hτ, opHat_apply μ _ hτ,
    opHat_apply μ _ hτ, ← integral_sub (hz h₁) (hz h₂)]
  rfl

omit [SecondCountableTopology X] in
/-- The Volterra-series columns `s ↦ S_s(·, y) b` are continuous on `[0, T]`. -/
theorem continuousOn_seriesCol (H : Volterra.ParametrixHyp μ Q R T A a β) (y : X) (b : V) :
    ContinuousOn (fun s => kcolL y b (Volterra.kernelSeries μ R H.hRc s)) (Icc 0 T) :=
  (kcolL y b).continuous.comp_continuousOn
    (Volterra.continuousOn_kernelSeries μ (hR := H.hRc) H.hT H.hA H.ha H.hR)

/-- **The column Volterra equation**: `c_t = −r_t − ∫₀ᵗ R_{t−s} c_s ds` in `X →ᵇ V`. -/
theorem volterra_col (H : Volterra.ParametrixHyp μ Q R T A a β) (y : X) (b : V) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    kcolL y b (Volterra.kernelSeries μ R H.hRc t) =
      -kcolL y b (Volterra.kernelHat R H.hRc t) -
        ∫ s in (0 : ℝ)..t,
          opHat μ R H.hRc (t - s) (kcolL y b (Volterra.kernelSeries μ R H.hRc s)) := by
  have hRcont : Continuous (opHat μ R H.hRc) :=
    (kOp μ).continuous.comp (Volterra.continuous_kernelHat H.hT H.hA H.ha H.hR)
  have hcc := continuousOn_seriesCol μ H y b
  have hint : IntervalIntegrable (fun s =>
      opHat μ R H.hRc (t - s) (kcolL y b (Volterra.kernelSeries μ R H.hRc s))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (hRcont.comp_continuousOn (continuous_const.sub continuous_id).continuousOn).clm_apply
      (hcc.mono ?_)
    rw [uIcc_of_le ht.1.le]
    exact Icc_subset_Icc le_rfl ht.2.le
  refine BoundedContinuousFunction.ext fun x => ?_
  rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, BoundedContinuousFunction.coe_neg,
    Pi.neg_apply, ← BoundedContinuousFunction.evalCLM_apply ℝ x (∫ s in (0 : ℝ)..t, _),
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint, kcolL_apply, kcolL_apply,
    Volterra.kernelSeries_apply_eq μ H.hT H.hA H.ha H.hR ⟨ht.1, ht.2.le⟩ x y,
    Volterra.kernelHat_apply ht.1]
  -- the convolution term
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s => ∫ z, (R s x z).comp (Volterra.kernelSeries μ R H.hRc (t - s) (z, y)) ∂μ)
    (a := 0) (b := t) t
  simp only [sub_sub_cancel, sub_self, sub_zero] at hsub
  have hconv : (∫ s in (0 : ℝ)..t,
      ∫ z, (R s x z).comp (Volterra.kernelSeries μ R H.hRc (t - s) (z, y)) ∂μ) b =
      ∫ s in (0 : ℝ)..t, ∫ z, R (t - s) x z (Volterra.kernelSeries μ R H.hRc s (z, y) b) ∂μ := by
    rw [← hsub]
    exact H.conv_apply_of μ R H.hRc (H.hrowR μ) ⟨ht.1, ht.2.le⟩ x y b
  have hpt : ∫ s in (0 : ℝ)..t, BoundedContinuousFunction.evalCLM ℝ x
      (opHat μ R H.hRc (t - s) (kcolL y b (Volterra.kernelSeries μ R H.hRc s))) =
      ∫ s in (0 : ℝ)..t, ∫ z, R (t - s) x z (Volterra.kernelSeries μ R H.hRc s (z, y) b) ∂μ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t by rw [ae_iff]; simp] with s hst hs
    rw [uIoc_of_le ht.1.le] at hs
    rw [BoundedContinuousFunction.evalCLM_apply,
      opHat_apply μ H.hRc (sub_pos.mpr (lt_of_le_of_ne hs.2 hst))]
    rfl
  rw [hpt, sub_apply, neg_apply, hconv]

/-- **The Levi columns are Duhamel columns**:
`E_t(x, y) b = (Q_t(·, y) b + ∫₀ᵗ Q_{t−s} S_s(·, y) b ds)(x)`. -/
theorem levi_col_eq (H : Volterra.ParametrixHyp μ Q R T A a β) (y : X) (b : V) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (x : X) :
    Volterra.levi μ Q R H.hRc t x y b =
      (kcolL y b (Volterra.kernelHat Q H.hQc t) +
        GraphDuhamel.duh (opHat μ Q H.hQc)
          (fun s => kcolL y b (Volterra.kernelSeries μ R H.hRc s)) t) x := by
  obtain ⟨CS, hCS0, hCS⟩ := H.exists_series_bound μ
  have hcb : ∀ s ∈ Icc 0 T, ‖kcolL y b (Volterra.kernelSeries μ R H.hRc s)‖ ≤ CS * ‖b‖ :=
    fun s hs => (norm_kcol_le _ y b).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hCS s hs) (norm_nonneg _))
  have hb := GraphDuhamel.norm_apply_le (norm_opHat_le μ H.hQc H.hA H.hrow) H.hA hcb
  have hcont := GraphDuhamel.continuousOn_apply
    ((continuousOn_opHat μ H.hQc).mono fun _ (h : _ ∈ Ioo (0 : ℝ) T) => h.1)
    (continuousOn_seriesCol μ H y b)
  have hint := GraphDuhamel.intervalIntegrable_conv
    (χ := fun τ s => opHat μ Q H.hQc τ (kcolL y b (Volterra.kernelSeries μ R H.hRc s)))
    H.hβ1 hb hcont ht
  rw [BoundedContinuousFunction.coe_add, Pi.add_apply, GraphDuhamel.duh,
    ← BoundedContinuousFunction.evalCLM_apply ℝ x (∫ s in (0 : ℝ)..t, _),
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint, H.levi_apply μ ⟨ht.1, ht.2.le⟩ x y b,
    kcolL_apply, Volterra.kernelHat_apply ht.1]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t by rw [ae_iff]; simp] with s hst hs
  rw [uIoc_of_le ht.1.le] at hs
  rw [BoundedContinuousFunction.evalCLM_apply,
    opHat_apply μ H.hQc (sub_pos.mpr (lt_of_le_of_ne hs.2 hst))]
  rfl

end KernelBCF

end IndexTheory

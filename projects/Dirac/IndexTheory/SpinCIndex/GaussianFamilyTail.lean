import IndexTheory.SpinCIndex.GaussianTail

/-!
# Moving Gaussian tails with an integrable majorant

The amplitude may depend on time, as in a backwards heat-kernel column. A
single integrable norm bound and a positive phase gap give both actual
integrability and a zero initial limit. No pointwise convergence of the
amplitudes is assumed. The geometric cutoff and phase comparison are inputs.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace IndexTheory.SpinCIndex
variable {X B : Type*} [MeasurableSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A time-dependent amplitude bounded by one integrable majorant has vanishing
Gaussian tail for every fixed real time power. Integrability at each small
positive time is part of the conclusion, not inferred from totalized integrals. -/
theorem gaussian_family_integrable_and_tendsto_zero
    (μ : Measure X) (e : X → ℝ) (F : ℝ → X → B) (w : X → ℝ) (a : ℝ)
    (he : AEMeasurable e μ) (hw : Integrable w μ)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hF : ∀ t ∈ Ioo 0 δ, AEStronglyMeasurable (F t) μ)
    (hbound : ∀ t ∈ Ioo 0 δ, ∀ y, ‖F t y‖ ≤ w y)
    (hgap : ∀ t ∈ Ioo 0 δ, ∀ y, F t y ≠ 0 → c ≤ e y) :
    (∀ t ∈ Ioo 0 δ, Integrable (fun y => (t ^ a * Real.exp (-e y / t)) • F t y) μ) ∧
    Tendsto (fun t : ℝ => ∫ y, (t ^ a * Real.exp (-e y / t)) • F t y ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hI (t : ℝ) (ht : t ∈ Ioo 0 δ) : Integrable (F t) μ :=
    hw.mono' (hF t ht) (Eventually.of_forall (hbound t ht))
  refine ⟨fun t ht => integrable_rpow_gaussian_smul_of_gap μ e (F t) a he
    (hI t ht) ht.1 (hgap t ht), ?_⟩
  have hlim := (Real.tendsto_rpow_mul_exp_neg_div_nhdsGT_zero a hc).mul_const (∫ y, w y ∂μ)
  simp only [zero_mul] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  exact (norm_integral_rpow_gaussian_smul_le μ e (F t) a (hI t ht) ht.1
    (hgap t ht)).trans (mul_le_mul_of_nonneg_left
      (integral_mono (hI t ht).norm hw (hbound t ht))
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le))

end IndexTheory.SpinCIndex

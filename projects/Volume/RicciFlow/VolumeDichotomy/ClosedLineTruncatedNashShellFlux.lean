/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineTruncatedNashNormalization
import RicciFlow.VolumeDichotomy.ClosedRegularHeatSingularFlux

/-! # Ordinary spacetime shell cost for the actual truncated Nash density

The measure here can be the ordinary regular spacetime volume. There is no
kernel change of measure and no finite-volume premise on the outer window.
The cutoff flux factor is supported in the genuine shell and has its usual
first-order r⁻¹ bound. The explicit cubic ordinary-volume decay pays this
cost, uniformly even when the positive truncation parameters vary.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- On an arbitrary ordinary-measure outer window, the literal truncated
Nash flux is integrable and tends to zero. The shell-volume input is explicit;
its transfer from the closed presentation is a separate geometric argument.
The factor D is the spatial cutoff-gradient contraction with the unit field. -/
theorem closedLine_truncated_nash_ordinary_shell_flux_tendsto_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {W : Set X} (hW : MeasurableSet W)
    (A : ℕ → Set X) (hAW : ∀ n, A n ⊆ W) (hA : ∀ n, MeasurableSet (A n))
    (age : X → ℝ) (hage : AEStronglyMeasurable age μ)
    (k D : ℕ → X → ℝ) (hk : ∀ n, AEStronglyMeasurable (k n) μ)
    (hD : ∀ n, AEStronglyMeasurable (D n) μ)
    (hz : ∀ n, ∀ x ∈ W, x ∉ A n → D n x = 0)
    (δ r : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hr : ∀ n, 0 < r n)
    (h0 : Tendsto r atTop (𝓝 0)) {α β M C V : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hband : ∀ᶠ n in atTop, ∀ x ∈ A n, age x ∈ Icc α β)
    (hcap : ∀ᶠ n in atTop, ∀ x ∈ A n, k n x ∈ Icc 0 M)
    (hfin : ∀ᶠ n in atTop, μ (A n) < ⊤)
    (hvol : ∀ᶠ n in atTop, μ.real (A n) ≤ V * (r n) ^ 3)
    (hgrad : ∀ᶠ n in atTop, ∀ x ∈ A n, |D n x| ≤ C / r n) :
    let F := fun n x => closedLineTruncatedNashDensity (δ n)
      (closedLineFourDimensionalNashNormalization (age x)) (k n x) * D n x
    (∀ᶠ n in atTop, IntegrableOn (F n) W μ) ∧
      Tendsto (fun n => ∫ x in W, F n x ∂μ) atTop (𝓝 0) := by
  intro F
  obtain ⟨B,hB,hbound⟩ := closedLine_truncated_nash_density_uniform_age_band
    (β := β) (M := M) hα
  have hc : AEStronglyMeasurable
      (fun x => closedLineFourDimensionalNashNormalization (age x)) μ := by
    apply (show Continuous closedLineFourDimensionalNashNormalization from ?_)
      |>.comp_aestronglyMeasurable hage
    unfold closedLineFourDimensionalNashNormalization
    fun_prop
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (closedLine_truncated_nash_density_aestronglyMeasurable (hδ n) hc (hk n)).mul (hD n)
  have hsmall : ∀ᶠ n in atTop, r n ≤ 1 :=
    (h0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono
      (fun _ hn => hn.le)
  have hb : ∀ᶠ n in atTop, ∀ x ∈ A n, |F n x| ≤ (B*C) / (r n) ^ 2 := by
    filter_upwards [hband,hcap,hgrad,hsmall] with n hn hc hg hs
    intro x hx
    have hv := hbound (δ n) (age x) (k n x) (hn x hx) (hc x hx)
    calc
      _ ≤ B * (C/r n) := by
        change |closedLineTruncatedNashDensity (δ n)
          (closedLineFourDimensionalNashNormalization (age x)) (k n x) * D n x| ≤ _
        rw [abs_mul]
        exact mul_le_mul hv (hg x hx) (abs_nonneg _) hB
      _ = (B*C)/r n := by ring
      _ ≤ (B*C)/(r n) ^ 2 := by
        apply (div_le_div_iff₀ (hr n) (sq_pos_of_pos (hr n))).2
        exact mul_le_mul_of_nonneg_left (by nlinarith [hr n]) (mul_nonneg hB hC)
  have heq (n : ℕ) : (∫ x in W, F n x ∂μ) = ∫ x in A n, F n x ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hW (hAW n)
    intro x hx
    change closedLineTruncatedNashDensity (δ n)
      (closedLineFourDimensionalNashNormalization (age x)) (k n x) * D n x = 0
    rw [hz n x hx.1 hx.2,mul_zero]
  refine ⟨?_,?_⟩
  · filter_upwards [hfin,hb] with n hn hbn
    have hi : IntegrableOn (F n) (A n) μ := by
      apply IntegrableOn.of_bound hn ((hFm n).mono_measure Measure.restrict_le_self)
        ((B*C)/(r n) ^ 2)
      filter_upwards [ae_restrict_mem (hA n)] with x hx
      simpa only [Real.norm_eq_abs] using hbn x hx
    apply IntegrableOn.of_inter_support hW
    apply hi.mono_set
    intro x hx
    by_contra hn
    apply hx.2
    change closedLineTruncatedNashDensity (δ n)
      (closedLineFourDimensionalNashNormalization (age x)) (k n x) * D n x = 0
    rw [hz n x hx.1 hn,mul_zero]
  · simp_rw [heq]
    exact regularHeat_singular_flux_tendsto_zero μ A F r hr h0
      (mul_nonneg hB hC) hfin hvol hb

end RicciFlow.VolumeDichotomy

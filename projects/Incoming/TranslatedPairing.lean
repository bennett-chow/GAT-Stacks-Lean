/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu upper distance argument.
-/
import SpatialEntry
import MetricPatchExtension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak convergence of one real metric coefficient on a chart

Use the affine background and the potential of the actual flow. At a
fixed compactly supported test transfer both spatial derivatives to the
test. Only the potential trace on the support enters the time limit.
-/

open Filter Function MeasureTheory Set
open scoped Topology ContDiff

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma translated_weight_trace {κ : E → ℝ} (hκ : Continuous κ)
    (hk : HasCompactSupport κ) {F : ℝ → E → ℝ}
    (hf : ∀ᶠ t in 𝓝[≥] (0 : ℝ), Continuous (F t))
    (htr : TendstoUniformlyOn F (F 0) (𝓝[>] 0) (tsupport κ)) :
    Tendsto (fun t => ∫ y, κ y * F t y ∂μ) (𝓝[>] 0) (𝓝 (∫ y, κ y * F 0 y ∂μ)) := by
  have h0 : Continuous (F 0) := hf.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
  have hmeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun y => κ y * F t y) μ :=
    (hf.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).mono fun _ ht =>
      (hκ.mul ht).aestronglyMeasurable
  have hb : Integrable (fun y => ‖κ y‖ * (‖F 0 y‖ + 1)) μ :=
    (hκ.norm.mul (h0.norm.add continuous_const)).integrable_of_hasCompactSupport
      hk.norm.mul_right
  refine tendsto_integral_filter_of_dominated_convergence _ hmeas ?_ hb ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp htr 1 one_pos] with t ht
    refine ae_of_all _ fun y => ?_
    rw [norm_mul]
    by_cases hy : y ∈ tsupport κ
    · have h := ht y hy
      rw [dist_comm, dist_eq_norm] at h
      exact mul_le_mul_of_nonneg_left
        (by linarith [norm_sub_norm_le (F t y) (F 0 y)]) (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hy]
  · refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ tsupport κ
    · exact tendsto_const_nhds.mul (htr.tendsto_at hy)
    simpa only [image_eq_zero_of_notMem_tsupport hy, zero_mul] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma translated_affine_pairing {β χ ψ : E → ℝ}
    (hβ : Continuous β) (hχ : Continuous χ) (hψ : Continuous ψ)
    (hk : HasCompactSupport ψ) :
    Tendsto (fun t : ℝ => ∫ y, ψ y * (β y + t * χ y) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ y, ψ y * (β y + 0 * χ y) ∂μ)) := by
  have iβ : Integrable (fun y => ψ y * β y) μ :=
    (hψ.mul hβ).integrable_of_hasCompactSupport hk.mul_right
  have iχ : Integrable (fun y => ψ y * χ y) μ :=
    (hψ.mul hχ).integrable_of_hasCompactSupport hk.mul_right
  have he (t : ℝ) :
      (∫ y, ψ y * (β y + t * χ y) ∂μ) =
        (∫ y, ψ y * β y ∂μ) + t * ∫ y, ψ y * χ y ∂μ := by
    rw [← integral_const_mul, ← integral_add iβ (iχ.const_mul t)]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  simp_rw [he]
  exact tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)

/-- Test the actual directional coefficient. The scalar plane operator
uses the real normalization with factor one half. Both the smoothness and
the coefficient identity are local. The identity is needed at time zero
and at all sufficiently small positive times. -/
theorem translated_pairing (J : E → E) (v : E)
    {O : Set E} (ho : IsOpen O) (hcv : Convex ℝ O) (h0 : (0 : E) ∈ O)
    {β χ ψ : E → ℝ} (hβ : ContinuousOn β O) (hχ : ContinuousOn χ O)
    (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (hs : tsupport ψ ⊆ O)
    {F g : ℝ → E → ℝ} (hf : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ContDiffOn ℝ ∞ (F t) O)
    (htr : TendstoUniformlyOn F (F 0) (𝓝[>] 0) (tsupport ψ))
    (heq : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ y ∈ tsupport ψ,
      g t y = β y + t * χ y +
        (fderiv ℝ (fderiv ℝ (F t)) y v v + fderiv ℝ (fderiv ℝ (F t)) y (J v) (J v)) / 2) :
    Tendsto (fun t => ∫ y, ψ y * g t y ∂μ) (𝓝[>] 0) (𝓝 (∫ y, ψ y * g 0 y ∂μ)) := by
  obtain ⟨U, hu, hsu, huo⟩ := normal_exists_closure_subset (isClosed_tsupport ψ) ho hs
  obtain ⟨ρ, hρ, hbound, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho isClosed_closure huo
  let Q := fun u => ρ u • u
  have hq : ContDiff ℝ ∞ Q := hρ.smul contDiff_id
  have hm (y : E) : Q y ∈ O := by
    by_cases hy : y ∈ support ρ
    · rw [hsupp] at hy
      exact hcv.smul_mem_of_zero_mem h0 hy (hbound (mem_range_self y))
    simp only [Q, notMem_support.mp hy, zero_smul]
    exact h0
  have he : EqOn Q id U := by
    intro y hy
    exact (congrArg (fun r : ℝ => r • y) ((hone y).mp (subset_closure hy))).trans (one_smul ℝ y)
  let κ := Real.spatialWeight J ψ v
  obtain ⟨hκ, hsub⟩ := Real.spatialWeight_regular J hψ v
  have hc : HasCompactSupport κ := hk.of_isClosed_subset (isClosed_tsupport _) hsub
  have hlim : TendstoUniformlyOn (fun t => F t ∘ Q) (F 0 ∘ Q) (𝓝[>] 0) (tsupport κ) :=
    (htr.comp Q).mono fun y hy => by
      change Q y ∈ tsupport ψ
      rw [he (hsu (hsub hy))]
      exact hsub hy
  have hβ' := hβ.comp_continuous hq.continuous hm
  have hχ' := hχ.comp_continuous hq.continuous hm
  have hp := translated_weight_trace (μ := μ) hκ hc
    (hf.mono fun _ ht => ht.continuousOn.comp_continuous hq.continuous hm) hlim
  have hb := translated_affine_pairing (μ := μ) hβ' hχ' hψ.continuous hk
  have hid : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      (∫ y, ψ y * ((β ∘ Q) y + t * (χ ∘ Q) y) ∂μ) +
        (∫ y, κ y * (F t ∘ Q) y ∂μ) = ∫ y, ψ y * g t y ∂μ := by
    filter_upwards [hf, heq] with t ht heqt
    obtain ⟨hsm, _, hess⟩ := metric_patch_potential ht hq hm hu he
    apply spatial_entry J v hsm (hβ'.add (continuous_const.mul hχ')) hψ hk
    intro y hy
    simp only [hess (hsu hy), Pi.add_apply, Pi.mul_apply, comp_apply, he (hsu hy), id_eq]
    exact heqt y hy
  rw [← hid.self_of_nhdsWithin (mem_Ici.mpr le_rfl)]
  exact (hb.add hp).congr' (hid.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))

end MMPCheck.Projective

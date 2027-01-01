/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.GaugeLipschitzConvolution

/-! # Mollification under a pointwise-varying local gauge bound

Let `F : V → ℝ` be continuous, `Z ⊆ V` compact, and suppose that at every `z ∈ Z` the increments
of `F` on the ball `B(z, δ)` are bounded by a positively homogeneous gauge `N z`:
`|F p - F p'| ≤ N z (p - p')` for `p, p' ∈ B(z, δ)`. Mollification at a radius `< δ / 4` gives a
smooth `h`, uniformly `ε`-close to `F` on `Z`, with `|Dh(z) v| ≤ N z v` at every `z ∈ Z`. Here
the gauge may depend on the point, as the metric does in a coordinate patch.

* `abs_normed_convolution_sub_le_of_ball`: if `|F (z - t) - F (z' - t)| ≤ c` for all `t` in the
  support of the bump, then `|(ρ ⋆ F) z - (ρ ⋆ F) z'| ≤ c`.
* `exists_contDiff_approx_of_local_gauge`: the smooth approximation.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric ContinuousLinearMap Set
open scoped Topology ContDiff Convolution

namespace RicciFlow.Analysis.GaugeLipschitz

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Mollification by a normed bump bounds an increment by any bound on the translated increments
over the support of the bump. -/
theorem abs_normed_convolution_sub_le_of_ball [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V] {μ : Measure V} [μ.IsAddHaarMeasure] (φ : ContDiffBump (0 : V))
    {F : V → ℝ} (hF : Continuous F) {z z' : V} {c : ℝ}
    (hloc : ∀ t ∈ ball (0 : V) φ.rOut, |F (z - t) - F (z' - t)| ≤ c) :
    |(φ.normed μ ⋆[lsmul ℝ ℝ, μ] F) z - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] F) z'| ≤ c := by
  have hi (x : V) : Integrable (fun t => φ.normed μ t • F (x - t)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      φ.integrable_normed.locallyIntegrable hF x
  simp only [convolution_def, lsmul_apply]
  rw [← integral_sub (hi z) (hi z'), ← Real.norm_eq_abs]
  calc
    ‖∫ t, φ.normed μ t • F (z - t) - φ.normed μ t • F (z' - t) ∂μ‖ ≤
        ∫ t, φ.normed μ t * c ∂μ := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
      filter_upwards [] with t
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t),
        Real.norm_eq_abs]
      by_cases ht : t ∈ ball (0 : V) φ.rOut
      · exact mul_le_mul_of_nonneg_left (hloc t ht) (φ.nonneg_normed t)
      · have h0 : φ.normed μ t = 0 := by
          rw [← Function.notMem_support, φ.support_normed_eq]
          exact ht
        rw [h0, zero_mul, zero_mul]
    _ = c := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- **Smooth approximation under a local gauge bound.** If at every point `z` of a compact set
`Z` the increments of the continuous `F` on `B(z, δ)` are bounded by a positively homogeneous
gauge `N z`, then for every `ε > 0` some smooth `h` is `ε`-close to `F` on `Z` and has
`|Dh(z) v| ≤ N z v` at every `z ∈ Z`. -/
theorem exists_contDiff_approx_of_local_gauge [FiniteDimensional ℝ V] {F : V → ℝ}
    (hF : Continuous F) {Z : Set V} (hZ : IsCompact Z) {N : V → V → ℝ}
    (hhom : ∀ z, ∀ c : ℝ, 0 < c → ∀ v, N z (c • v) = c * N z v) {δ : ℝ} (hδ : 0 < δ)
    (hN : ∀ z ∈ Z, ∀ p ∈ ball z δ, ∀ p' ∈ ball z δ, |F p - F p'| ≤ N z (p - p'))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : V → ℝ, ContDiff ℝ ∞ h ∧ (∀ z ∈ Z, |h z - F z| ≤ ε) ∧
      ∀ z ∈ Z, ∀ v, |fderiv ℝ h z v| ≤ N z v := by
  borelize V
  let μ : Measure V := Measure.addHaar
  -- uniform continuity on a compact neighbourhood of `Z`
  have hK : IsCompact (cthickening 1 Z) := hZ.cthickening
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  set r : ℝ := min (δ / 4) (min η 1 / 2) with hrdef
  have hr : 0 < r := lt_min (by linarith) (by have := lt_min hη one_pos; linarith)
  have hrδ : r ≤ δ / 4 := min_le_left _ _
  have hrη : r < η := by
    have h1 : r ≤ min η 1 / 2 := min_le_right _ _
    have h2 : min η 1 ≤ η := min_le_left _ _
    have h3 := lt_min hη one_pos
    linarith
  have hr1 : r < 1 := by
    have h1 : r ≤ min η 1 / 2 := min_le_right _ _
    have h2 : min η 1 ≤ 1 := min_le_right _ _
    linarith
  let φ : ContDiffBump (0 : V) := ⟨r / 2, r, by positivity, by linarith⟩
  have hsm : ContDiff ℝ ∞ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] F) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
      hF.locallyIntegrable
  refine ⟨φ.normed μ ⋆[lsmul ℝ ℝ, μ] F, hsm, fun z hz => ?_, fun z hz v => ?_⟩
  · rw [← Real.dist_eq]
    refine φ.dist_normed_convolution_le hF.aestronglyMeasurable fun x hx => ?_
    have hxz : dist x z < r := hx
    have hzK : z ∈ cthickening 1 Z := self_subset_cthickening Z hz
    have hxK : x ∈ cthickening 1 Z :=
      mem_cthickening_of_dist_le x z 1 Z hz (by linarith)
    exact (hunif x hxK z hzK (hxz.trans hrη)).le
  · have hd : DifferentiableAt ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] F) z :=
      hsm.differentiable (by simp) z
    have ht := (hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
    refine le_of_tendsto ht.abs ?_
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t • v‖ < δ / 2 := by
      have hc : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
          tendsto_id.smul_const v
        rwa [zero_smul] at h0
      have h2 := hc.eventually (ball_mem_nhds (0 : V) (by linarith : (0 : ℝ) < δ / 2))
      refine nhdsWithin_le_nhds (h2.mono fun t ht => ?_)
      simpa [mem_ball, dist_zero_right] using ht
    filter_upwards [self_mem_nhdsWithin, hsmall] with t (htpos : 0 < t) htv
    rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos htpos, inv_mul_le_iff₀ htpos, ← hhom z t htpos]
    refine abs_normed_convolution_sub_le_of_ball φ hF fun t' ht' => ?_
    have ht'r : ‖t'‖ < r := by simpa [mem_ball, dist_zero_right] using ht'
    have hp : z + t • v - t' ∈ ball z δ := by
      rw [mem_ball, dist_eq_norm]
      have : z + t • v - t' - z = t • v - t' := by abel
      rw [this]
      calc ‖t • v - t'‖ ≤ ‖t • v‖ + ‖t'‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 4 := add_lt_add htv (ht'r.trans_le hrδ)
        _ ≤ δ := by linarith
    have hp' : z - t' ∈ ball z δ := by
      rw [mem_ball, dist_eq_norm]
      have : z - t' - z = -t' := by abel
      rw [this, norm_neg]
      linarith
    have hdiff : z + t • v - t' - (z - t') = t • v := by abel
    have key := hN z hz _ hp _ hp'
    rwa [hdiff] at key

end RicciFlow.Analysis.GaugeLipschitz

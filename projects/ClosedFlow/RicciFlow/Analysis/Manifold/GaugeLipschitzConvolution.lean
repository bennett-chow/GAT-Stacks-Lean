/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Mollification of functions with a gauge bound on their increments

Let `N : E → ℝ` be a "gauge" and `f : E → ℝ` continuous with `|f z - f z'| ≤ N (z - z')`.
Mollification by a normed bump preserves this bound exactly, since
`(ρ ⋆ f)(z) - (ρ ⋆ f)(z') = ∫ ρ(t) (f(z - t) - f(z' - t)) dt` and `(z - t) - (z' - t) = z - z'`.
With `N (x, s) = Lx ‖x‖ + Lt |s|` on `E × ℝ` this is the anisotropic (space/time) Lipschitz
bound used in the smoothing step of Bamler III, Lemma 15.27(b).

* `abs_normed_convolution_sub_le`: the gauge bound passes to `ρ ⋆ f`.
* `exists_contDiff_approx_of_abs_sub_le`: if `N → 0` at `0`, for every `ε > 0` there is a smooth
  `h` with `|h - f| ≤ ε` and the same gauge bound.
* `abs_fderiv_apply_le_of_abs_sub_le`: a differentiable `h` with a positively homogeneous gauge
  bound has `|Dh(z) v| ≤ N v`.
* `exists_contDiff_approx_spaceTime`: the space-time case `N (x, s) = Lx ‖x‖ + Lt |s|`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric ContinuousLinearMap Set
open scoped Topology ContDiff Convolution

namespace RicciFlow.Analysis.GaugeLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mollification by a normed bump preserves a gauge bound on increments. -/
theorem abs_normed_convolution_sub_le [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    (hf : Continuous f) {N : E → ℝ} (hN : ∀ z z', |f z - f z'| ≤ N (z - z')) (z z' : E) :
    |(φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) z - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) z'| ≤ N (z - z') := by
  have hi (x : E) : Integrable (fun t => φ.normed μ t • f (x - t)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      φ.integrable_normed.locallyIntegrable hf x
  simp only [convolution_def, lsmul_apply]
  rw [← integral_sub (hi z) (hi z'), ← Real.norm_eq_abs]
  calc
    ‖∫ t, φ.normed μ t • f (z - t) - φ.normed μ t • f (z' - t) ∂μ‖ ≤
        ∫ t, φ.normed μ t * N (z - z') ∂μ := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
      filter_upwards [] with t
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t),
        Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa only [sub_sub_sub_cancel_right] using hN (z - t) (z' - t)
    _ = N (z - z') := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- **Smooth approximation preserving a gauge bound.** If `|f z - f z'| ≤ N (z - z')` and
`N → 0` at `0`, then for every `ε > 0` there is a smooth `h` with `|h - f| ≤ ε` and the same
gauge bound. -/
theorem exists_contDiff_approx_of_abs_sub_le [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : Continuous f) {N : E → ℝ} (hN : ∀ z z', |f z - f z'| ≤ N (z - z'))
    (hN0 : Tendsto N (𝓝 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ (∀ z, |h z - f z| ≤ ε) ∧
      ∀ z z', |h z - h z'| ≤ N (z - z') := by
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hN0.eventually (gt_mem_nhds hε))
  let φ : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨φ.normed μ ⋆[lsmul ℝ ℝ, μ] f,
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
      hf.locallyIntegrable, fun z => ?_, abs_normed_convolution_sub_le φ hf hN⟩
  rw [← Real.dist_eq]
  refine φ.dist_normed_convolution_le hf.aestronglyMeasurable fun x hx => ?_
  rw [Real.dist_eq]
  refine (hN x z).trans (le_of_lt (hball ?_))
  rw [mem_ball, dist_zero_right, ← dist_eq_norm]
  exact (mem_ball.1 hx).trans (by change r / 2 < r; linarith)

/-- A differentiable function with a positively homogeneous gauge bound on its increments has
`|Dh(z) v| ≤ N v`. -/
theorem abs_fderiv_apply_le_of_abs_sub_le {h : E → ℝ} {z : E} (hd : DifferentiableAt ℝ h z)
    {N : E → ℝ} (hN : ∀ z z', |h z - h z'| ≤ N (z - z'))
    (hhom : ∀ c : ℝ, 0 < c → ∀ v, N (c • v) = c * N v) (v : E) :
    |fderiv ℝ h z v| ≤ N v := by
  have ht := (hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  refine le_of_tendsto ht.abs ?_
  filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
  rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos htpos, inv_mul_le_iff₀ htpos, ← hhom t htpos]
  simpa using hN (z + t • v) z

/-- **Space-time mollification with separate spatial and time Lipschitz bounds.** A continuous
`f : E × ℝ → ℝ` with `|f(x, s) - f(x', s')| ≤ Lx ‖x - x'‖ + Lt |s - s'|` has, for every
`ε > 0`, a smooth `ε`-approximation `h` with `|∂ₓh · v| ≤ Lx ‖v‖` and `|∂ₛh| ≤ Lt`. -/
theorem exists_contDiff_approx_spaceTime [FiniteDimensional ℝ E] {f : E × ℝ → ℝ}
    (hf : Continuous f) {Lx Lt : ℝ}
    (hfb : ∀ x x' s s', |f (x, s) - f (x', s')| ≤ Lx * ‖x - x'‖ + Lt * |s - s'|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E × ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ z, |h z - f z| ≤ ε) ∧
      (∀ z (v : E), |fderiv ℝ h z (v, 0)| ≤ Lx * ‖v‖) ∧ ∀ z, |fderiv ℝ h z (0, 1)| ≤ Lt := by
  let N : E × ℝ → ℝ := fun z => Lx * ‖z.1‖ + Lt * |z.2|
  have hN : ∀ z z', |f z - f z'| ≤ N (z - z') := fun z z' => by
    simpa [N] using hfb z.1 z'.1 z.2 z'.2
  have hNc : Continuous N := by fun_prop
  have hN0 : Tendsto N (𝓝 0) (𝓝 0) := by simpa [N] using hNc.tendsto 0
  have hhom : ∀ c : ℝ, 0 < c → ∀ v, N (c • v) = c * N v := fun c hc v => by
    simp only [N, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, abs_mul,
      Real.norm_eq_abs, abs_of_pos hc]
    ring
  obtain ⟨h, hh, hclose, hgauge⟩ := exists_contDiff_approx_of_abs_sub_le hf hN hN0 hε
  have hd : ∀ z, DifferentiableAt ℝ h z := fun z => hh.differentiable (by simp) z
  refine ⟨h, hh, hclose, fun z v => ?_, fun z => ?_⟩
  · simpa [N] using abs_fderiv_apply_le_of_abs_sub_le (hd z) hgauge hhom (v, 0)
  · simpa [N] using abs_fderiv_apply_le_of_abs_sub_le (hd z) hgauge hhom (0, 1)

end RicciFlow.Analysis.GaugeLipschitz

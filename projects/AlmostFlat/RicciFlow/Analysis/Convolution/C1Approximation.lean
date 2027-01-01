/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Convolution.Approximation
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Smooth approximation with actual first-derivative control

Convolution of a compactly supported C1 map approximates both its values and
its actual Fréchet derivative uniformly. The derivative convergence is in
operator norm. This supplies the local analytic input for smooth approximation
of C1 maps; it does not yet assert approximation of manifold-valued maps or
preservation of global diffeomorphisms.
-/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology Convolution ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

section Measure
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [CompleteSpace F] in
/-- Scalar convolution commutes with the actual operator-valued first
derivative of a compactly supported C1 map. -/
theorem HasCompactSupport.fderiv_scalar_convolution_right
    {f : E → F} (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f)
    {κ : E → ℝ} (hκ : LocallyIntegrable κ μ) (x : E) :
    fderiv ℝ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
  have hL : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR E =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F)) := by
    ext r A
    rfl
  rw [(hc.hasFDerivAt_convolution_right _ hκ hf x).fderiv, hL]

/-- Mollified first derivatives converge uniformly in operator norm. -/
theorem ContDiffBump.tendstoUniformly_fderiv_normed_convolution
    {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : E)}
    (hr : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {f : E → F} (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) :
    TendstoUniformly
      (fun i => fderiv ℝ ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f))
      (fderiv ℝ f) l := by
  have hd (i : ι) :
      fderiv ℝ ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) =
        (φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ f := by
    funext x
    exact hc.fderiv_scalar_convolution_right hf
      ((φ i).contDiff_normed (n := 1)).continuous.locallyIntegrable x
  simp_rw [hd]
  exact ContDiffBump.tendstoUniformly_normed_convolution hr
    ((hc.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv (by simp)))

end Measure

/-- Compactly supported C1 maps into a Banach space have smooth compactly
supported approximations with uniform control of both values and derivatives. -/
theorem HasCompactSupport.exists_contDiff_C1_approx
    {f : E → F} (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, ‖g x - f x‖ < ε) ∧ (∀ x, ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let φ : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hvalue := ContDiffBump.tendstoUniformly_normed_convolution (μ := μ) hφ
    (hc.uniformContinuous_of_continuous hf.continuous)
  have hderiv := ContDiffBump.tendstoUniformly_fderiv_normed_convolution (μ := μ) hφ hc hf
  obtain ⟨n, hn, hdn⟩ := ((Metric.tendstoUniformly_iff.mp hvalue ε hε).and
    (Metric.tendstoUniformly_iff.mp hderiv ε hε)).exists
  refine ⟨(φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f,
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _
      (φ n).contDiff_normed hf.continuous.locallyIntegrable,
    (φ n).hasCompactSupport_normed.convolution _ hc, ?_, ?_⟩
  · intro x
    simpa only [dist_eq_norm, norm_sub_rev] using hn x
  · intro x
    simpa only [dist_eq_norm, norm_sub_rev] using hdn x

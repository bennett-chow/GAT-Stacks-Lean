/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.PositiveBlock
import DifferentialGeometry.Analysis.Integration.Convolution.Derivatives
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # A Lipschitz representative from positive blocks

Use translated probability bumps directly in the current inequality. After
convolution the bound holds for all directions at every interior point.
Convergence on a single full measure set suffices to recover the representative.
-/

open Set Metric Filter
open scoped ContDiff Topology Convolution NNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} {w : ℕ → E → ℝ} {u : E → ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {B C R : ℝ}

/-- A translated smooth bump reads the mixed current as the negative of
the derivative of the mollification. Qin's convolution formula differentiates
the kernel, without any assumed spatial regularity of the weak limit. -/
theorem HasPositiveBlockLimit.norm_fderiv_bump_le
    (h : HasPositiveBlockLimit μ U w u g B) (hu : LocallyIntegrable u μ)
    (hg : Continuous g) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (κ : ContDiffBump (0 : E)) (x : E)
    (inside : closedBall x κ.rOut ⊆ U)
    (bound : ∀ y ∈ closedBall x κ.rOut, ∀ v, g y v v ≤ C ^ 2 * ‖v‖ ^ 2) :
    ‖fderiv ℝ (κ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x‖ ≤ √B * C := by
  let φ : E → ℝ := fun y => κ.normed μ (x - y)
  have hk : ContDiff ℝ ∞ (κ.normed μ) := κ.contDiff_normed
  have hφ : ContDiff ℝ ∞ φ := hk.comp (contDiff_const.sub contDiff_id)
  have hc : HasCompactSupport φ :=
    κ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  have hs : tsupport φ ⊆ closedBall x κ.rOut := by
    intro y hy
    have hxy : x - y ∈ tsupport (κ.normed μ) :=
      tsupport_comp_subset_preimage (κ.normed μ) (continuous_const.sub continuous_id) hy
    rw [κ.tsupport_normed_eq, mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm] at hxy
    exact hxy
  have hp (y : E) : 0 ≤ φ y := κ.nonneg_normed _
  have hi : (∫ y, φ y ∂μ) = 1 := (integral_sub_left_eq_self (κ.normed μ) μ x).trans
    κ.integral_normed
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have hder (y : E) : fderiv ℝ φ y v = -(fderiv ℝ (κ.normed μ) (x - y) v) := by
    have hd := (hk.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    change fderiv ℝ (κ.normed μ ∘ (fun z : E => x - z)) y v = _
    rw [hd.fderiv]
    simp
  have moment : (∫ y, φ y * g y v v ∂μ) ≤ C ^ 2 * ‖v‖ ^ 2 := by
    calc
      _ ≤ ∫ y, φ y * (C ^ 2 * ‖v‖ ^ 2) ∂μ := by
        apply integral_mono
        · exact (hφ.continuous.mul ((hg.clm_apply continuous_const).clm_apply
            continuous_const)).integrable_of_hasCompactSupport hc.mul_right
        · exact (hφ.continuous.integrable_of_hasCompactSupport hc).mul_const _
        intro y
        by_cases hy : φ y = 0
        · simp [hy]
        exact mul_le_mul_of_nonneg_left (bound y (hs (subset_tsupport φ hy)) v) (hp y)
      _ = _ := by rw [integral_mul_const, hi, one_mul]
  have sq := (h.integral_sq_le hφ hc (hs.trans inside) hp hi v).trans
    (mul_le_mul_of_nonneg_left moment hB)
  simp_rw [hder, neg_mul, integral_neg, neg_sq] at sq
  rw [fderiv_convolution_left_apply _ κ.hasCompactSupport_normed (hk.of_le (by simp)) hu,
    convolution_eq_swap]
  change ‖∫ y, fderiv ℝ (κ.normed μ) (x - y) v * u y ∂μ‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hB, mul_assoc]
  exact sq


/-- On the inner half of a chart ball all mollifiers of sufficiently small
radius have the same Lipschitz constant. -/
theorem HasPositiveBlockLimit.dist_bump_le
    (h : HasPositiveBlockLimit μ U w u g B) (hu : LocallyIntegrable u μ)
    (hg : Continuous g) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (inside : ball (0 : E) R ⊆ U)
    (bound : ∀ y ∈ ball (0 : E) R, ∀ v, g y v v ≤ C ^ 2 * ‖v‖ ^ 2)
    (κ : ContDiffBump (0 : E)) (hκ : κ.rOut ≤ R / 2)
    {x y : E} (hx : x ∈ ball (0 : E) (R / 2)) (hy : y ∈ ball (0 : E) (R / 2)) :
    dist ((κ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)
      ((κ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) y) ≤ √B * C * dist x y := by
  let f := κ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  have diff (z : E) : DifferentiableAt ℝ f z :=
    (κ.hasCompactSupport_normed.hasFDerivAt_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) κ.contDiff_normed hu z).differentiableAt
  have deriv (z : E) (hz : z ∈ ball (0 : E) (R / 2)) : ‖fderiv ℝ f z‖ ≤ √B * C := by
    have sub : closedBall z κ.rOut ⊆ ball (0 : E) R := by
      intro a ha
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at ha
      linarith [dist_triangle a z 0]
    exact h.norm_fderiv_bump_le hu hg hB hC κ z (sub.trans inside)
      (fun a ha => bound a (sub ha))
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_ball (0 : E) (R / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => diff z) deriv hy hx

/-- A continuous version exists on a neighborhood of the normalized center.
The extension outside the small ball carries no claim of agreement with `u`. -/
theorem HasPositiveBlockLimit.exists_lipschitz_version
    (h : HasPositiveBlockLimit μ U w u g B) (hU : U ∈ 𝓝 (0 : E))
    (hu : LocallyIntegrable u μ) (hg : Continuous g) (h₀ : ∀ v, g 0 v v ≤ ‖v‖ ^ 2)
    (hB : 0 ≤ B) (hC : 1 < C) :
    ∃ (r : ℝ) (f : E → ℝ), 0 < r ∧ (u =ᵐ[μ.restrict (ball 0 r)] f) ∧
      LipschitzWith ⟨√B * C, mul_nonneg (Real.sqrt_nonneg _) (by linarith)⟩ f := by
  obtain ⟨a, ha, sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨b, hb, hg'⟩ := exists_ball_metric_upper hg h₀ hC
  let R := min a b
  have hR : 0 < R := lt_min ha hb
  have inside := (ball_subset_ball (min_le_left a b)).trans sub
  have bound (y : E) (hy : y ∈ ball (0 : E) R) := hg' y (ball_subset_ball (min_le_right a b) hy)
  let κ (i : ℕ) : ContDiffBump (0 : E) :=
    ⟨(1 / ((i : ℝ) + 1)) / 2, 1 / ((i : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  have shrink : Tendsto (fun i => (κ i).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let F (i : ℕ) := (κ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  let good := {x | Tendsto (fun i => F i x) atTop (𝓝 (u x))}
  have full : ∀ᵐ x ∂μ, x ∈ good :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) shrink
      (Eventually.of_forall fun i => by dsimp [κ]; linarith) hu
  have lip : LipschitzOnWith ⟨√B * C, mul_nonneg (Real.sqrt_nonneg _) (by linarith)⟩
      u (ball (0 : E) (R / 2) ∩ good) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    change Tendsto (fun i => F i x) atTop (𝓝 (u x)) at hx'
    change Tendsto (fun i => F i y) atTop (𝓝 (u y)) at hy'
    apply le_of_tendsto (hx'.dist hy')
    filter_upwards [shrink.eventually (gt_mem_nhds (half_pos hR))] with i hi
    exact h.dist_bump_le hu hg hB (by linarith : 0 ≤ C) inside bound (κ i) hi.le hx hy
  obtain ⟨f, hf, eq⟩ := lip.extend_real
  refine ⟨R / 2, f, half_pos hR, ?_, hf⟩
  filter_upwards [ae_restrict_of_ae full, ae_restrict_mem (μ := μ)
    (measurableSet_ball (x := (0 : E)) (ε := R / 2))] with x hx hx'
  exact eq ⟨hx', hx⟩

end MeasureTheory

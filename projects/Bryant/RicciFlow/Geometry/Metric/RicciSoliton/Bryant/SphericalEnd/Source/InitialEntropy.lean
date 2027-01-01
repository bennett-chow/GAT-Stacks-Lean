/-
Copyright 2026 The DifferentialGeometry contributors and Bennett Chow.
SPDX-License-Identifier: Apache-2.0
This file adapts the compact logarithmic Sobolev and Perelman W estimates of
Ziyang Qin's DifferentialGeometry (10ddf1ae) to dimension four.
-/
import DifferentialGeometry.Analysis.Integration.EntropyJensen
import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Intrinsic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.LowerBound

/-! # Initial entropy of a closed four-dimensional source

The critical Sobolev exponent in dimension four is four. The resulting coefficient
of `-log τ` is two. Keeping that coefficient is essential when `τ` tends to zero.
The argument follows Perelman's logarithmic Sobolev estimate and Ziyang Qin's
three-dimensional Lean proof in `Analysis/Sobolev/Manifold/LogSobolev.lean`.
-/

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Integration DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.PDE.RicciFlow.Entropy
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- Logarithmic Sobolev control in terms of the critical four-dimensional Sobolev constant. -/
theorem logSobolev_four_of_critical_bound (g : SmoothRiemannianMetric I M)
    {D : ℝ} (hD : 0 < D) (τmax : ℝ)
    (hS : ∀ {v : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ v →
      lpNorm v 4 (riemannianVolumeMeasure I M g) ^ 2 ≤ D *
        ((∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) +
          ∫ x, g.inner x (gradFun g v x) (gradFun g v x) ∂(riemannianVolumeMeasure I M g))) :
    ∀ τ ∈ Ioc 0 τmax, ∀ {v : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, 0 < v x) → (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 →
      ∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂(riemannianVolumeMeasure I M g) ≤
        2 * τ * (∫ x, g.inner x (gradFun g v x) (gradFun g v x)
          ∂(riemannianVolumeMeasure I M g)) - 2 * Real.log τ +
          (2 * Real.log D + 2 * τmax - 2) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  intro τ hτ v hv hp hv₂
  let A := ∫ x, g.inner x (gradFun g v x) (gradFun g v x) ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => metric_inner_self_nonneg g x _
  have hi {w : M → ℝ} (hw : Continuous w) : Integrable w μ :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlog := entropy_le_moment μ (q := (4 : ℝ)) (by norm_num)
    (Filter.Eventually.of_forall hp) (hi (hv.continuous.pow 2)) hv₂
    (hi ((hv.continuous.pow 2).mul (hv.continuous.log fun x => (hp x).ne')))
    (by
      refine (hi (hv.continuous.pow 4)).congr (Filter.Eventually.of_forall fun x => ?_)
      exact (Real.rpow_natCast (v x) 4).symm)
  have hfour : ∫ x, v x ^ (4 : ℝ) ∂μ = (lpNorm v 4 μ) ^ 4 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hv.continuous.aestronglyMeasurable]
    simp_rw [Real.norm_eq_abs, abs_of_pos (hp _)]
    norm_num only [ENNReal.toReal_ofNat, one_div]
    have hpos : 0 ≤ ∫ x, v x ^ (4 : ℝ) ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hp x).le _
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow hpos (by norm_num : (4 : ℕ) ≠ 0)).symm
  rw [hfour, Real.log_pow] at hlog
  have hsz : lpNorm v 4 μ ^ 2 ≤ D * (1 + A) := by
    simpa only [hv₂] using hS hv
  have hvnorm : 0 < lpNorm v 4 μ := by
    have hm : MemLp v 4 μ := hv.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    refine lt_of_le_of_ne lpNorm_nonneg (Ne.symm ((lpNorm_eq_zero hm (by norm_num)).not.mpr ?_))
    intro hzero
    have hz : (fun x => v x ^ 2) =ᵐ[μ] (0 : M → ℝ) := by
      filter_upwards [hzero] with x hx
      simp [hx]
    have : (∫ x, v x ^ 2 ∂μ) = 0 := by simpa using integral_congr_ae hz
    linarith [show (∫ x, v x ^ 2 ∂μ) = 1 from hv₂]
  have hlogNorm := Real.log_le_log (sq_pos_of_pos hvnorm) hsz
  rw [Real.log_pow, Real.log_mul hD.ne' (by positivity)] at hlogNorm
  have hτA := Real.log_le_sub_one_of_pos (mul_pos hτ.1 (by positivity : 0 < 1 + A))
  rw [Real.log_mul hτ.1.ne' (by positivity)] at hτA
  change ∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ ≤
    2 * τ * A - 2 * Real.log τ + (2 * Real.log D + 2 * τmax - 2)
  norm_num only [Nat.cast_ofNat, show (4 : ℝ) - 2 = 2 by norm_num] at hlog hlogNorm
  linarith [hτ.2]

/-- Uniform scale-dependent logarithmic Sobolev inequality on a fixed closed four-manifold. -/
theorem logSobolev_closed_four (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (τmax : ℝ) :
    ∃ B : ℝ, ∀ τ ∈ Ioc 0 τmax, ∀ {v : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, 0 < v x) → (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 →
      ∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂(riemannianVolumeMeasure I M g) ≤
        2 * τ * (∫ x, g.inner x (gradFun g v x) (gradFun g v x)
          ∂(riemannianVolumeMeasure I M g)) - 2 * Real.log τ + B := by
  obtain ⟨C, _, hS⟩ := sobolev_two_integral g (by norm_num [hdim])
  let D := 2 * C ^ 2 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨_, logSobolev_four_of_critical_bound g hD τmax ?_⟩
  intro v hv
  have h := hS hv
  norm_num [hdim] at h
  refine h.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (add_nonneg ?_ ?_))
  · exact integral_nonneg fun x => sq_nonneg _
  · exact integral_nonneg fun x => metric_inner_self_nonneg g x _

/-- A scalar lower bound and a logarithmic Sobolev inequality control W with explicit constants. -/
theorem w_density_lower_of_logSobolev_four (g : SmoothRiemannianMetric I M)
    {τmax K₀ B : ℝ} (hK₀ : 0 ≤ K₀) (hlow : ∀ x, -K₀ ≤ metricScalarAt g x)
    (hB : ∀ τ ∈ Ioc 0 τmax, ∀ {v : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ v → (∀ x, 0 < v x) →
      (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 →
      ∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂(riemannianVolumeMeasure I M g) ≤
        2 * τ * (∫ x, g.inner x (gradFun g v x) (gradFun g v x)
          ∂(riemannianVolumeMeasure I M g)) - 2 * Real.log τ + B) :
    ∀ τ ∈ Ioc 0 τmax, ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u →
      (∀ x, 0 < u x) → (∫ x, u x ∂(riemannianVolumeMeasure I M g)) = 1 →
      -τmax * K₀ - B - 2 * Real.log (4 * Real.pi) - 4 ≤
        wFunctional (riemannianVolumeMeasure I M g) 4 τ (metricScalarAt g)
          (fun x => g.inner x (gradientFun g (perelmanPotential 4 τ u) x)
            (gradientFun g (perelmanPotential 4 τ u) x)) (perelmanPotential 4 τ u) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let R := metricScalarAt g
  have hR : Continuous R := (metricScalar_smooth g).continuous
  intro τ hτ u hu hpos hunit
  let v := fun x => Real.sqrt (u x)
  have hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v := fun x =>
    (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (hu x)
  have hvpos (x : M) : 0 < v x := Real.sqrt_pos.mpr (hpos x)
  have hu_eq : (fun x => v x * v x) = u := funext fun x => Real.mul_self_sqrt (hpos x).le
  have hm : ∫ x, v x ^ 2 ∂μ = 1 := by simpa only [pow_two, hu_eq] using hunit
  let G := fun x => g.inner x (gradFun g v x) (gradFun g v x)
  let A := ∫ x, G x ∂μ
  let S := ∫ x, R x * v x ^ 2 ∂μ
  let E₀ := ∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ
  have hG : Continuous G :=
    (TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨_, hv⟩)
      (gradG g ⟨_, hv⟩)).congr (fun _ => rfl)
  have hi {w : M → ℝ} (hw : Continuous w) : Integrable w μ :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg₀ : 0 ≤ A := integral_nonneg fun x => metric_inner_self_nonneg g x _
  have hscal : -K₀ ≤ S := by
    calc -K₀ = ∫ x, -K₀ * v x ^ 2 ∂μ := by rw [integral_const_mul, hm, mul_one]
         _ ≤ S := integral_mono (hi (continuous_const.mul (hv.continuous.pow 2)))
           (hi (hR.mul (hv.continuous.pow 2)))
           (fun x => mul_le_mul_of_nonneg_right (hlow x) (sq_nonneg _))
  have hent : E₀ ≤ 2 * τ * A - 2 * Real.log τ + B := hB τ hτ hv hvpos hm
  let c := Real.log (perelmanDensityPrefactor 4 τ) - 4
  have hc : c = -2 * (Real.log (4 * Real.pi) + Real.log τ) - 4 := by
    simp only [c, log_prefactor 4 hτ.1, Real.log_mul (by positivity : 4 * Real.pi ≠ 0) hτ.1.ne']
    push_cast
    ring
  have heq :
      wFunctional μ 4 τ R
        (fun x => g.inner x (gradientFun g (perelmanPotential 4 τ u) x)
          (gradientFun g (perelmanPotential 4 τ u) x)) (perelmanPotential 4 τ u) =
          4 * τ * A + τ * S - E₀ + c := by
    rw [← hu_eq, w_square_form μ g 4 hτ.1 R hv hvpos]
    have h₁ := (hi hG).const_mul (4 * τ)
    have h₂ := (hi (hR.mul (hv.continuous.pow 2))).const_mul τ
    have h₃ := hi ((hv.continuous.pow 2).mul ((hv.continuous.pow 2).log
      (fun x => pow_ne_zero 2 (hvpos x).ne')))
    have h₄ := (hi (hv.continuous.pow 2)).const_mul c
    calc _ = ∫ x, (4 * τ * G x + τ * (R x * v x ^ 2) - v x ^ 2 * Real.log (v x ^ 2)) +
            c * v x ^ 2 ∂μ := by
              apply integral_congr_ae
              filter_upwards with x
              simp only [G, c, gradient_eq_gradFun, pow_two]
              push_cast
              ring
         _ = _ := by
              have e₁ := integral_add ((h₁.add h₂).sub h₃) h₄
              have e₂ := integral_sub (h₁.add h₂) h₃
              have e₃ := integral_add h₁ h₂
              simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply] at e₁ e₂ e₃
              rw [e₁, e₂, e₃, integral_const_mul, integral_const_mul, integral_const_mul,
                hm, mul_one]
  change _ ≤ wFunctional μ 4 τ R _ _
  rw [heq, hc]
  have hs := mul_le_mul_of_nonneg_left hscal hτ.1.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) hK₀, mul_nonneg hτ.1.le hg₀]

/-- The four-dimensional fixed-metric lower bound for Perelman's W functional, uniform
over all normalized smooth positive probability densities and all scales up to `τmax`. -/
theorem w_density_lower_four (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (τmax : ℝ) :
    ∃ B : ℝ, ∀ τ ∈ Ioc 0 τmax, ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
      (∀ x, 0 < u x) → (∫ x, u x ∂(riemannianVolumeMeasure I M g)) = 1 →
      B ≤ wFunctional (riemannianVolumeMeasure I M g) 4 τ (metricScalarAt g)
        (fun x => g.inner x (gradientFun g (perelmanPotential 4 τ u) x)
          (gradientFun g (perelmanPotential 4 τ u) x)) (perelmanPotential 4 τ u) := by
  obtain ⟨B, hB⟩ := logSobolev_closed_four g hdim τmax
  have hR := (metricScalar_smooth g).continuous
  obtain ⟨K, hK⟩ := (isCompact_range hR.abs).bddAbove
  refine ⟨_, w_density_lower_of_logSobolev_four g (le_max_left 0 K) ?_ hB⟩
  intro x
  exact (abs_le.mp ((hK ⟨x, rfl⟩).trans (le_max_right 0 K))).1

end BryantBlueprint

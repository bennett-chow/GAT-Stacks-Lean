/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedSourceLogSobolev
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Uniform lower bound for Perelman's W on a closed four-dimensional slice -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At a fixed closed four-dimensional metric, one lower bound works for every
normalized positive smooth density and every backwards scale up to T. -/
theorem wFunctional_four_uniform_lower (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (T : ℝ) :
    ∃ B : ℝ, ∀ τ ∈ Ioc 0 T, ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u →
      (∀ x, 0 < u x) → (∫ x, u x ∂riemannianVolumeMeasure I M g) = 1 →
      B ≤ wFunctional (riemannianVolumeMeasure I M g) 4 τ (metricScalarAt g)
        (normGradSqFun g (perelmanPotential 4 τ u)) (perelmanPotential 4 τ u) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have integrable_cont {w : M → ℝ} (h : Continuous w) : Integrable w μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let R := metricScalarAt g
  have hR : Continuous R := (metricScalar_smooth g).continuous
  obtain ⟨K, hK⟩ := (isCompact_range hR.abs).bddAbove
  let K₀ := max 0 K
  have hK₀ : 0 ≤ K₀ := le_max_left _ _
  obtain ⟨L, hL⟩ := logSobolev_four_of_compact g hdim T
  refine ⟨-T * K₀ - L - 2 * Real.log (4 * Real.pi) - 4, ?_⟩
  intro τ hτ u hu hp hm
  let v (x : M) := Real.sqrt (u x)
  have hv : ContMDiff I 𝓘(ℝ) ∞ v := fun x =>
    (Real.contDiffAt_sqrt (hp x).ne').contMDiffAt.comp x (hu x)
  have hpos (x : M) : 0 < v x := Real.sqrt_pos.mpr (hp x)
  have hvu : (fun x => v x * v x) = u := funext fun x => Real.mul_self_sqrt (hp x).le
  have hm' : (∫ x, v x ^ 2 ∂μ) = 1 := by simpa only [sq, hvu, μ] using hm
  let G := normGradSqFun g v
  let S (x : M) := R x * v x ^ 2
  let H (x : M) := v x ^ 2 * Real.log (v x ^ 2)
  have hv₂ : Continuous (fun x => v x ^ 2) := hv.continuous.pow 2
  have hG : Integrable G μ := integrable_cont (normGradSqFun_continuous g hv)
  have hS : Integrable S μ := integrable_cont (hR.mul hv₂)
  have hH : Integrable H μ := integrable_cont
    (hv₂.mul (hv₂.log fun x => (sq_pos_of_pos (hpos x)).ne'))
  have hlow : -K₀ ≤ ∫ x, S x ∂μ := by
    have hb := integral_mono ((integrable_cont hv₂).const_mul (-K₀)) hS
      (fun x => mul_le_mul_of_nonneg_right
        ((abs_le.mp ((hK ⟨x,rfl⟩).trans (le_max_right 0 K))).1) (sq_nonneg (v x)))
    simpa only [integral_const_mul, hm', mul_one] using hb
  let c := Real.log (perelmanDensityPrefactor 4 τ) - 4
  have he : wFunctional μ 4 τ R (normGradSqFun g (perelmanPotential 4 τ u))
      (perelmanPotential 4 τ u) =
      (4*τ) * (∫ x, G x ∂μ) + τ * (∫ x, S x ∂μ) - (∫ x, H x ∂μ) + c := by
    have hw := w_square_form μ g 4 hτ.1 R hv hpos
    rw [hvu] at hw
    simp only [gradient_eq_gradFun] at hw
    rw [show wFunctional μ 4 τ R (normGradSqFun g (perelmanPotential 4 τ u))
        (perelmanPotential 4 τ u) = _ from hw]
    calc
      _ = ∫ x, 4 * τ * G x + τ * S x - H x + c * v x ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [G, S, H, c, normGradSqFun_def, sq, Nat.cast_ofNat]
        ring
      _ = _ := by
        have h₁ := integral_add (((hG.const_mul (4*τ)).add (hS.const_mul τ)).sub hH)
          ((integrable_cont hv₂).const_mul c)
        have h₂ := integral_sub ((hG.const_mul (4*τ)).add (hS.const_mul τ)) hH
        have h₃ := integral_add (hG.const_mul (4*τ)) (hS.const_mul τ)
        simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul, hm', mul_one] at h₁ h₂ h₃
        linarith
  have hent := hL τ hτ v hv hpos hm'
  change (∫ x, H x ∂μ) ≤ 2 * τ * (∫ x, G x ∂μ) - 2 * Real.log τ + L at hent
  have hg₀ : 0 ≤ ∫ x, G x ∂μ := integral_nonneg (normGradSqFun_nonneg g v)
  have hpref := log_prefactor 4 hτ.1
  rw [Real.log_mul (by positivity : (4 * Real.pi : ℝ) ≠ 0) hτ.1.ne'] at hpref
  norm_num at hpref
  rw [he]
  dsimp only [c]
  nlinarith [mul_nonneg hτ.1.le hg₀, mul_nonneg (sub_nonneg.mpr hτ.2) hK₀,
    mul_le_mul_of_nonneg_left hlow hτ.1.le]

end RicciFlow.VolumeDichotomy

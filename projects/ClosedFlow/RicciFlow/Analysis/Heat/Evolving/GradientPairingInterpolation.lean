/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Weighted first moments of gradient pairings

Interpolate an actual pairing's first moment with the mixed fourth-weight
energy. The scalar fields stay on their original closed time band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A continuous signed weight and two smooth fields have an integrable
weighted pairing, controlled by its first moment and actual mixed energy. -/
theorem gradient_pairing_weight_interpolation
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T β : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (u v w : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ)) (hβ : 0 < β) (p : M) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let P := fun t x => (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (v t) x)
    let F := fun t => ∫ x, |w t x| * |P t x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ β⁻¹ * (∫ t in s..d, ∫ x, |P t x| ∂ν t) +
        β * Real.sqrt (∫ t in s..d, ∫ x, normGradSqFun (g t) (u t) x ∂ν t) *
          Real.sqrt (∫ t in s..d, ∫ x, w t x ^ 4 * normGradSqFun (g t) (v t) x ∂ν t) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let P := fun t x => (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (v t) x)
  let U := fun t x => Real.sqrt (normGradSqFun (g t) (u t) x)
  let V := fun t x => w t x ^ 2 * Real.sqrt (normGradSqFun (g t) (v t) x)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hP : ContinuousOn (Function.uncurry P) (Icc s d ×ˢ univ) :=
    (gradient_pairing_contMDiffOn_family g hm u v hu hv).continuousOn
  have hU : ContinuousOn (Function.uncurry U) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := u) hm hu).continuousOn.sqrt
  have hV : ContinuousOn (Function.uncurry V) (Icc s d ×ˢ univ) :=
    (hw.pow 2).mul
      (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := v) hm hv).continuousOn.sqrt
  have hF := hw.abs.mul hP.abs
  have hB := (hU.mul hV).abs
  have hmov (f : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime f hc
  have hFi := (hmov (fun t x => |w t x| * |P t x|) hF).intervalIntegrable_of_Icc
    (μ := volume) hsd
  have hPi := (hmov (fun t x => |P t x|) hP.abs).intervalIntegrable_of_Icc (μ := volume) hsd
  have hBi := (hmov (fun t x => |U t x * V t x|) hB).intervalIntegrable_of_Icc (μ := volume) hsd
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, |w t x| * |P t x| ∂ν t) ≤
      β⁻¹ * (∫ x, |P t x| ∂ν t) + β * (∫ x, |U t x * V t x| ∂ν t) := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi (f : ℝ → M → ℝ)
        (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) : Integrable (f t) (ν t) :=
      (continuousOn_univ.mp (ContinuousOn.uncurry_left t ht hc)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hA := (hi (fun t x => |P t x|) hP.abs).const_mul β⁻¹
    have hC := (hi (fun t x => |U t x * V t x|) hB).const_mul β
    have hp (x : M) : |w t x| * |P t x| ≤ β⁻¹ * |P t x| + β * |U t x * V t x| := by
      have hweight : |w t x| ≤ β⁻¹ + β * w t x ^ 2 := by
        apply (mul_le_mul_iff_right₀ hβ).mp
        rw [mul_add, mul_inv_cancel₀ hβ.ne']
        have hh := sq_nonneg (β * |w t x| - 1)
        simp only [sub_sq, mul_pow, sq_abs, one_pow, mul_one] at hh
        nlinarith only [hh, mul_nonneg hβ.le (abs_nonneg (w t x))]
      have hinner := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (g t) x
        (gradientFun (g t) (u t) x) (gradientFun (g t) (v t) x)
      change |P t x| ≤ U t x * Real.sqrt (normGradSqFun (g t) (v t) x) at hinner
      have hc : w t x ^ 2 * |P t x| ≤ U t x * V t x := by
        apply (mul_le_mul_of_nonneg_left hinner (sq_nonneg _)).trans_eq
        dsimp only [V]
        ring
      have hUV : 0 ≤ U t x * V t x :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
      calc
        _ ≤ (β⁻¹ + β * w t x ^ 2) * |P t x| :=
          mul_le_mul_of_nonneg_right hweight (abs_nonneg _)
        _ = β⁻¹ * |P t x| + β * (w t x ^ 2 * |P t x|) := by ring
        _ ≤ β⁻¹ * |P t x| + β * (U t x * V t x) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hβ.le)
        _ = _ := by rw [abs_of_nonneg hUV]
    have hh := integral_mono (hi (fun t x => |w t x| * |P t x|) hF) (hA.add hC) hp
    simp only [Pi.add_apply] at hh
    rw [integral_add hA hC] at hh
    simpa only [integral_const_mul] using hh
  have hb := intervalIntegral.integral_mono_on (μ := volume) hsd hFi
    ((hPi.const_mul β⁻¹).add (hBi.const_mul β)) hpoint
  rw [intervalIntegral.integral_add (hPi.const_mul β⁻¹) (hBi.const_mul β)] at hb
  simp only [intervalIntegral.integral_const_mul] at hb
  have hcs := (abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd hdT hTb
    p U V hU hV).2
  have he (t : ℝ) (x : M) : V t x ^ 2 = w t x ^ 4 * normGradSqFun (g t) (v t) x := by
    dsimp only [V]
    rw [mul_pow, Real.sq_sqrt (normGradSqFun_nonneg _ _ _)]
    ring
  simp_rw [he, show ∀ t x, U t x ^ 2 = normGradSqFun (g t) (u t) x from
    fun t x => Real.sq_sqrt (normGradSqFun_nonneg _ _ _)] at hcs
  refine ⟨(hmov (fun t x => |w t x| * |P t x|) hF).integrableOn_Icc, hb.trans ?_⟩
  simpa only [mul_assoc] using add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs hβ.le)

end RicciFlow.Analysis.Heat.Evolving

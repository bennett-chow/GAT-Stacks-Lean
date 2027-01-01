/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-! # Gradient energy from a time-integrated fourth moment -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A weighted fourth-moment budget controls the integrated gradient energy.
The budget is integrated in time, with no slice-wise bound assumed. -/
theorem integral_gradient_sq_le_of_weighted_fourth_moment
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T A : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (p : M)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ * (normGradSqFun (g t) (u t) x) ^ 2
      ∂conjugateKernelMeasure g K T p t) ≤ A) :
    (∫ t in s..d, ∫ x, normGradSqFun (g t) (u t) x
      ∂conjugateKernelMeasure g K T p t) ≤ (d - s) + (T - s) * A := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let q := fun t => normGradSqFun (g t) (u t)
  let f := fun t x => (T - t)⁻¹ * q t x ^ 2
  let Q := fun t => ∫ x, q t x ∂ν t
  let P := fun t => ∫ x, f t x ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hqc : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g hmetric u hu
  have hfc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ) :=
    ((continuousOn_const.sub continuousOn_fst).inv₀
      (fun z hz => ne_of_gt (sub_pos.mpr (hz.1.2.trans_lt hdT)))).mul (hqc.pow 2)
  have hQc : ContinuousOn Q (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT)) hTb p
      htime q hqc
  have hPc : ContinuousOn P (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT)) hTb p
      htime f hfc
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) : Q t ≤ 1 + (T - s) * P t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hqs : Continuous (q t) := continuousOn_univ.mp
      (hqc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hfs : Continuous (f t) := continuousOn_univ.mp
      (hfc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hqi : Integrable (q t) (ν t) :=
      hqs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfi : Integrable (f t) (ν t) :=
      hfs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hτ : 1 ≤ (T - s) * (T - t)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (sub_pos.mpr (ht.2.trans_lt hdT))]
      linarith [ht.1]
    have hp (x : M) : q t x ≤ 1 + (T - s) * f t x := by
      have hh := mul_le_mul_of_nonneg_right hτ (sq_nonneg (q t x))
      change q t x ≤ 1 + (T - s) * ((T - t)⁻¹ * q t x ^ 2)
      nlinarith [sq_nonneg (q t x - 1)]
    have hb := integral_mono hqi ((integrable_const 1).add (hfi.const_mul (T - s))) hp
    simp only [Pi.add_apply] at hb
    simpa only [integral_add (integrable_const 1) (hfi.const_mul (T - s)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] using hb
  have hQi : IntervalIntegrable Q volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hQc)
  have hPi : IntervalIntegrable P volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hPc)
  calc
    _ ≤ ∫ t in s..d, 1 + (T - s) * P t :=
      intervalIntegral.integral_mono_on hsd hQi
        (intervalIntegrable_const.add (hPi.const_mul _)) hpoint
    _ = (d - s) + (T - s) * ∫ t in s..d, P t := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hPi.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul, mul_one]
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr (hsd.trans hdT.le))) _

end RicciFlow.Analysis.Heat.Evolving

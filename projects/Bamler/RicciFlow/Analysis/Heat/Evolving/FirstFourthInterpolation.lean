/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # First/fourth interpolation under moving kernel measures

A scalar cutoff estimate controls the actual second moment by the first
and fourth moments. All spatial and time integrability follow from joint
continuity on the original closed band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A jointly continuous signed observable has an integrable second moment,
controlled by its actual first and fourth moments at any positive cutoff. -/
theorem second_moment_time_integrable_and_le_first_fourth
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T L : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ)) (hL : 0 < L) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let F := fun t => ∫ x, u t x ^ 2 ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ L * (∫ t in s..d, ∫ x, |u t x| ∂ν t) +
        L⁻¹ ^ 2 * (∫ t in s..d, ∫ x, u t x ^ 4 ∂ν t) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun t => ∫ x, u t x ^ 2 ∂ν t
  let U := fun t => ∫ x, |u t x| ∂ν t
  let V := fun t => ∫ x, u t x ^ 4 ∂ν t
  have hscalar (z : ℝ) : z ^ 2 ≤ L * |z| + L⁻¹ ^ 2 * z ^ 4 := by
    by_cases hz : |z| ≤ L
    · have hsmall := mul_le_mul_of_nonneg_right hz (abs_nonneg z)
      have hfour : 0 ≤ L⁻¹ ^ 2 * z ^ 4 := by positivity
      nlinarith only [hsmall, hfour, sq_abs z]
    · have hlarge : L ≤ |z| := (lt_of_not_ge hz).le
      have hsq : L ^ 2 ≤ z ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ L + |z| by positivity)
        nlinarith only [hm, sq_abs z]
      have hp : L ^ 2 * z ^ 2 ≤ z ^ 4 := by
        nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg z)]
      have heq : L⁻¹ ^ 2 * (L ^ 2 * z ^ 2) = z ^ 2 := by
        field_simp
      calc
        z ^ 2 = L⁻¹ ^ 2 * (L ^ 2 * z ^ 2) := heq.symm
        _ ≤ L⁻¹ ^ 2 * z ^ 4 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
        _ ≤ L * |z| + L⁻¹ ^ 2 * z ^ 4 :=
          le_add_of_nonneg_left (mul_nonneg hL.le (abs_nonneg z))
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => u t x ^ 2) (hu.pow 2)
  have hUc : ContinuousOn U (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => |u t x|) hu.abs
  have hVc : ContinuousOn V (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => u t x ^ 4) (hu.pow 4)
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ L * U t + L⁻¹ ^ 2 * V t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hus : Continuous (u t) := continuousOn_univ.mp (hu.uncurry_left t ht)
    have hFi : Integrable (fun x => u t x ^ 2) (ν t) :=
      (hus.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hUi : Integrable (fun x => |u t x|) (ν t) :=
      hus.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hVi : Integrable (fun x => u t x ^ 4) (ν t) :=
      (hus.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum : Integrable (fun x => L * |u t x| + L⁻¹ ^ 2 * u t x ^ 4) (ν t) :=
      (hUi.const_mul L).add (hVi.const_mul (L⁻¹ ^ 2))
    calc
      F t ≤ ∫ x, L * |u t x| + L⁻¹ ^ 2 * u t x ^ 4 ∂ν t :=
        integral_mono hFi hsum (fun x => hscalar (u t x))
      _ = L * U t + L⁻¹ ^ 2 * V t := by
        rw [integral_add (hUi.const_mul L) (hVi.const_mul (L⁻¹ ^ 2)),
          integral_const_mul, integral_const_mul]
  have hFi : IntervalIntegrable F volume s d := hFc.intervalIntegrable_of_Icc hsd
  have hUi : IntervalIntegrable U volume s d := hUc.intervalIntegrable_of_Icc hsd
  have hVi : IntervalIntegrable V volume s d := hVc.intervalIntegrable_of_Icc hsd
  have hsum : IntervalIntegrable (fun t => L * U t + L⁻¹ ^ 2 * V t) volume s d :=
    (hUi.const_mul L).add (hVi.const_mul (L⁻¹ ^ 2))
  refine ⟨hFc.integrableOn_Icc, ?_⟩
  calc
    (∫ t in s..d, F t) ≤ ∫ t in s..d, L * U t + L⁻¹ ^ 2 * V t :=
      intervalIntegral.integral_mono_on hsd hFi hsum hp
    _ = L * (∫ t in s..d, U t) + L⁻¹ ^ 2 * (∫ t in s..d, V t) := by
      rw [intervalIntegral.integral_add (hUi.const_mul L) (hVi.const_mul (L⁻¹ ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end RicciFlow.Analysis.Heat.Evolving

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Calculus.BackwardTimeWeight

/-! # Lower polynomial moments from time-weighted higher moments -/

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

/-- A time-weighted higher absolute moment bounds every lower natural
moment. All time and spatial integrability follow from joint continuity;
no moment bound at individual times is assumed. -/
theorem integral_abs_pow_le_of_weighted_higher_moment
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T L A : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ))
    (m n k : ℕ) (hmn : m ≤ n) (hL : T - s ≤ L)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ k * |u t x| ^ n
      ∂conjugateKernelMeasure g K T p t) ≤ A) :
    (∫ t in s..d, ∫ x, |u t x| ^ m ∂conjugateKernelMeasure g K T p t) ≤
      (d - s) + L ^ k * A := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let U := fun t => ∫ x, |u t x| ^ m ∂ν t
  let V := fun t => ∫ x, |u t x| ^ n ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hUc : ContinuousOn U (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => |u t x| ^ m) (hu.abs.pow m)
  have hVc : ContinuousOn V (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => |u t x| ^ n) (hu.abs.pow n)
  have hUi : IntervalIntegrable U volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hUc)
  have hVi : IntervalIntegrable V volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hVc)
  have hp (t : ℝ) (ht : t ∈ Icc s d) : U t ≤ 1 + V t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hus : Continuous (u t) := continuousOn_univ.mp
      (hu.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have humi : Integrable (fun x => |u t x| ^ m) (ν t) :=
      (hus.abs.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have huni : Integrable (fun x => |u t x| ^ n) (ν t) :=
      (hus.abs.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hh (x : M) : |u t x| ^ m ≤ 1 + |u t x| ^ n := by
      rcases le_total |u t x| 1 with hx | hx
      · exact (pow_le_one₀ (abs_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ hx hmn).trans (le_add_of_nonneg_left zero_le_one)
    have hh' := integral_mono humi ((integrable_const 1).add huni) hh
    simpa only [Pi.pow_def, Pi.add_apply, integral_add (integrable_const 1) huni, integral_const,
      probReal_univ, smul_eq_mul, mul_one] using hh'
  have hV : (∫ t in s..d, V t) ≤ L ^ k * A := by
    have hh := intervalIntegral.integral_le_pow_mul_inv_pow_weight hsd hdT hL hVi
      (fun t _ => integral_nonneg (fun x => pow_nonneg (abs_nonneg _) _)) k
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg
      ((sub_nonneg.mpr (hsd.trans hdT.le)).trans hL) k)
    simpa only [integral_const_mul] using hA
  calc
    _ ≤ ∫ t in s..d, 1 + V t :=
      intervalIntegral.integral_mono_on hsd hUi (intervalIntegrable_const.add hVi) hp
    _ = (d - s) + ∫ t in s..d, V t := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hVi,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul, mul_one]
    _ ≤ _ := add_le_add_right hV _

end RicciFlow.Analysis.Heat.Evolving

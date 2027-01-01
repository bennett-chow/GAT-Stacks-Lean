/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # Interpolation of weighted moving energies -/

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

/-- A nonnegative density and weight on the original closed time band have
an integrable product, bounded by the unweighted and squared-weight energies.
All spatial and time integrability follow from joint continuity. -/
theorem weighted_product_time_integrable_and_le_sqrt_energies
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (F w : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ))
    (hF0 : ∀ t ∈ Icc s d, ∀ x, 0 ≤ F t x)
    (hw0 : ∀ t ∈ Icc s d, ∀ x, 0 ≤ w t x) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    IntegrableOn (fun t => ∫ x, F t x * w t x ∂ν t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, F t x * w t x ∂ν t) ≤
        Real.sqrt (∫ t in s..d, ∫ x, F t x ∂ν t) *
          Real.sqrt (∫ t in s..d, ∫ x, F t x * w t x ^ 2 ∂ν t) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  have hh := abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd hdT hTb p
    (fun t x => Real.sqrt (F t x)) (fun t x => Real.sqrt (F t x) * w t x)
    hF.sqrt (hF.sqrt.mul hw)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hcont := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdT)) hTb p htime (fun t x => F t x * w t x) (hF.mul hw)
  refine ⟨hcont.integrableOn_Icc, ?_⟩
  have hmid : (∫ t in s..d, ∫ x, F t x * w t x ∂ν t) =
      ∫ t in s..d, ∫ x, |Real.sqrt (F t x) * (Real.sqrt (F t x) * w t x)| ∂ν t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← mul_assoc, Real.mul_self_sqrt (hF0 t ht' x),
      abs_of_nonneg (mul_nonneg (hF0 t ht' x) (hw0 t ht' x))]
  rw [hmid]
  apply hh.2.trans_eq
  congr 1
  · congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
    apply integral_congr_ae
    filter_upwards [] with x
    exact Real.sq_sqrt (hF0 t ht' x)
  · congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
    apply integral_congr_ae
    filter_upwards [] with x
    rw [mul_pow, Real.sq_sqrt (hF0 t ht' x)]

end RicciFlow.Analysis.Heat.Evolving

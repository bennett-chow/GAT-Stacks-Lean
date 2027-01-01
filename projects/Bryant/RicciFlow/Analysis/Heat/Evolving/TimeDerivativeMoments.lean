/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Manifold.WithinParameterDerivative

/-! # Ordinary time-derivative moments on a closed time band -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every natural absolute time-derivative moment has an integrable
actual-kernel expectation under closed-band joint smoothness. No
extension of smoothness beyond the original interval is required. -/
theorem time_deriv_abs_pow_time_integrable
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (m : ℕ) :
    IntegrableOn (fun t => ∫ x, |deriv (fun r => u r x) t| ^ m
      ∂conjugateKernelMeasure g K T p t) (Icc s d) := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [Icc_self]
    exact integrableOn_singleton (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
  let D := fun t x => derivWithin (fun r => u r x) (Icc s d) t
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) := by
    intro z hz
    exact (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn z hz
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hFc := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd'.trans hdT))
    hTb p htime (fun t x => |D t x| ^ m) (hDc.abs.pow m)
  apply hFc.integrableOn_Icc.congr
  filter_upwards [eventually_deriv_eq_derivWithin_Icc u s d] with t ht
  apply integral_congr_ae
  filter_upwards with x
  rw [ht x]

end RicciFlow.Analysis.Heat.Evolving

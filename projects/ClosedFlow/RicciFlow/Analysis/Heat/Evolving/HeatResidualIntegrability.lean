/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.WithinHeatResidual

/-! # Heat-residual moments on the original closed time band

The ordinary time derivative need not be continuous at the two endpoints.
Within derivatives provide a continuous representative with the same time
integrals. No behavior of the test function outside the band is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every natural absolute moment of the ordinary heat residual has an
integrable actual-kernel expectation on a closed band before the pole. -/
theorem heat_residual_abs_pow_time_integrable
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (m : ℕ) :
    IntegrableOn (fun t => ∫ x,
      |deriv (fun r => u r x) t - laplacian (LeviCivita (g t)) (g t) (u t) x| ^ m
        ∂conjugateKernelMeasure g K T p t) (Icc s d) := by
  rcases hsd.eq_or_lt with rfl | hsd
  · simp only [Icc_self]
    exact integrableOn_singleton (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (fun t ht => ⟨(htime ht).1, (htime ht).2.trans hTb⟩) Subset.rfl)
  have hv := contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd) hmetric hu
  let v := fun t x => derivWithin (fun r => u r x) (Icc s d) t -
    laplacian (LeviCivita (g t)) (g t) (u t) x
  have hvc : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ) := by
    intro z hz
    exact hv.continuousOn z hz
  have hFc := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans hdT))
    hTb p htime (fun t x => |v t x| ^ m) (hvc.abs.pow m)
  apply hFc.integrableOn_Icc.congr
  filter_upwards [eventually_deriv_eq_derivWithin_Icc u s d] with t ht
  apply integral_congr_ae
  filter_upwards with x
  rw [ht x]

end RicciFlow.Analysis.Heat.Evolving

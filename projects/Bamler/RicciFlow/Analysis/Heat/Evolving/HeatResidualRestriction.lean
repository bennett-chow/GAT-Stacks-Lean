/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.WithinHeatResidual

/-! # Restricting the actual L1 heat residual to a smaller time band

The smaller band's within derivatives can differ at its endpoints.
They agree with the original derivatives at interior times, which
suffices for the integral comparison.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Restriction decreases the actual L1 heat residual, with derivatives
taken within each band's own domain. The smaller band may be degenerate
or share either endpoint with the original band. -/
theorem integral_abs_heat_residualWithin_mono_subband
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d u v T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvd : v ≤ d)
    (hdT : d < T) (hTb : T ≤ b) (p : M) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    (∫ t in u..v, ∫ x,
      |derivWithin (fun r => f r x) (Icc u v) t -
        laplacian (LeviCivita (g t)) (g t) (f t) x| ∂ν t) ≤
      ∫ t in s..d, ∫ x,
        |derivWithin (fun r => f r x) (Icc s d) t -
          laplacian (LeviCivita (g t)) (g t) (f t) x| ∂ν t := by
  dsimp only
  have hsd : s ≤ d := hsu.trans (huv.trans hvd)
  rcases huv.eq_or_lt with rfl | huv'
  · rw [intervalIntegral.integral_same]
    exact intervalIntegral.integral_nonneg_of_forall hsd
      (fun _ => integral_nonneg (fun _ => abs_nonneg _))
  have hsd' : s < d := hsu.trans_lt (huv'.trans_le hvd)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let R := fun t x => |derivWithin (fun r => f r x) (Icc s d) t -
    laplacian (LeviCivita (g t)) (g t) (f t) x|
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hf).continuousOn.abs
  have hRi : IntervalIntegrable (fun t => ∫ x, R t x ∂ν t) volume s d :=
    (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime R hRc).intervalIntegrable_of_Icc hsd
  have he : (∫ t in u..v, ∫ x,
      |derivWithin (fun r => f r x) (Icc u v) t -
        laplacian (LeviCivita (g t)) (g t) (f t) x| ∂ν t) =
      ∫ t in u..v, ∫ x, R t x ∂ν t := by
    apply intervalIntegral.integral_congr_Ioo_of_le huv
    intro t ht
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [R]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds (hsu.trans_lt ht.1) (ht.2.trans_le hvd))]
  rw [he]
  exact intervalIntegral.integral_mono_interval hsu huv hvd
    (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => abs_nonneg _))) hRi

end RicciFlow.Analysis.Heat.Evolving

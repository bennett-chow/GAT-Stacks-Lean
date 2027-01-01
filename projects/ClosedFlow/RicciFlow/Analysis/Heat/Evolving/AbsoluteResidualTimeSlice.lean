/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AbsoluteResidualIntegral
import RicciFlow.Analysis.Calculus.IntegralMeanValue

/-! # Conjugate L1 time-slice control from the preceding average

The residual is evaluated on the original closed time band. No extension
to a larger interval or to the kernel pole is needed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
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

/-- Conjugate L1 growth between any two ordered times is controlled by
exactly the original-band absolute heat residual. Both times may be
endpoints, and they may coincide. -/
theorem conjugate_integral_abs_le_of_subinterval
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T v w : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : v ∈ Icc s d) (hw : w ∈ Icc s d) (hvw : v ≤ w) :
    (∫ x, |u w x| ∂conjugateKernelMeasure g K T p w) ≤
      (∫ x, |u v x| ∂conjugateKernelMeasure g K T p v) +
        ∫ t in s..d, ∫ x,
          |derivWithin (fun r => u r x) (Icc s d) t - sliceLaplacian g t (u t) x|
          ∂conjugateKernelMeasure g K T p t := by
  have hsd : s ≤ d := hv.1.trans hv.2
  rcases hsd.eq_or_lt with rfl | hsd'
  · have hv' : v = s := le_antisymm hv.2 hv.1
    have hw' : w = s := le_antisymm hw.2 hw.1
    simp only [hv', hw', intervalIntegral.integral_same, add_zero, le_refl]
  let ν := fun t => conjugateKernelMeasure g K T p t
  let R := fun t x => derivWithin (fun r => u r x) (Icc s d) t -
    sliceLaplacian g t (u t) x
  let B := fun t => ∫ x, |R t x| ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hu).continuousOn
  have hBc : ContinuousOn B (Icc s d) := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdT)) hTb p htime _ hRc.abs
  have hwhole := intervalIntegral.integral_mono_interval hv.1 hvw hw.2
    (Filter.Eventually.of_forall (fun t => show 0 ≤ B t from
      integral_nonneg (fun _ => abs_nonneg _)))
    (hBc.intervalIntegrable_of_Icc (μ := volume) hsd)
  have hsub := conjugate_integral_abs_le_initial_add_heat_residual hK hg
    (has.trans hv.1) hvw (hw.2.trans_lt hdT) hTb p u
    (hu.mono (prod_mono (Icc_subset_Icc hv.1 hw.2) Subset.rfl))
  have heq : (∫ t in v..w, ∫ x,
      |derivWithin (fun r => u r x) (Icc v w) t - sliceLaplacian g t (u t) x| ∂ν t) =
      ∫ t in v..w, B t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hvw
    intro t ht
    have htt : t ∈ Ioo s d := ⟨hv.1.trans_lt ht.1, ht.2.trans_le hw.2⟩
    simp only [B, R, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds htt.1 htt.2)]
  change (∫ x, |u w x| ∂ν w) ≤ (∫ x, |u v x| ∂ν v) + ∫ t in s..d, B t
  rw [heq] at hsub
  exact hsub.trans (add_le_add_right hwhole _)

/-- A conjugate L1 time slice is bounded by any preceding nontrivial
window's average plus the original-band absolute heat residual. All
smoothness and residuals refer to the original band. -/
theorem conjugate_integral_abs_le_time_average_add_heat_residual
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T c e t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hsc : s ≤ c) (hce : c < e) (het : e ≤ t) (htd : t ≤ d) :
    (∫ x, |u t x| ∂conjugateKernelMeasure g K T p t) ≤
      (∫ r in c..e, ∫ x, |u r x| ∂conjugateKernelMeasure g K T p r) / (e - c) +
        ∫ r in s..d, ∫ x,
          |derivWithin (fun q => u q x) (Icc s d) r - sliceLaplacian g r (u r) x|
          ∂conjugateKernelMeasure g K T p r := by
  let F := fun r => ∫ x, |u r x| ∂conjugateKernelMeasure g K T p r
  have hsd : s ≤ d := hsc.trans (hce.le.trans (het.trans htd))
  have htime : Icc s d ⊆ Icc a T := fun r hr => ⟨has.trans hr.1, hr.2.trans hdT.le⟩
  have hFc : ContinuousOn F (Icc s d) := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdT)) hTb p htime _ hu.continuousOn.abs
  have hsub : Icc c e ⊆ Icc s d := Icc_subset_Icc hsc (het.trans htd)
  have heq : (∫ r in c..e, F r) ≤ (e - c) * ((∫ r in c..e, F r) / (e - c)) := by
    rw [mul_div_cancel₀ _ (sub_pos.mpr hce).ne']
  obtain ⟨v, hv, hbound⟩ := exists_time_le_of_integral_le_mul hce (hFc.mono hsub) heq
  have hpoint := conjugate_integral_abs_le_of_subinterval hK hg has hdT hTb p u hu
    (hsub hv) ⟨hsc.trans (hce.le.trans het), htd⟩ (hv.2.trans het)
  exact hpoint.trans (add_le_add_left hbound _)

end RicciFlow.Analysis.Heat.Evolving

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! # Variation of actual conjugate means controlled by the heat residual -/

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

/-- The difference of conjugate means at any two times is bounded by the
actual spacetime L1 heat residual on the original closed band. The two
times need not be ordered or interior. No Ricci equation, zero-mean
normalization or test extension beyond the band is assumed. -/
theorem abs_conjugate_integral_sub_le_heat_residual
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T v w : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : v ∈ Icc s d) (hw : w ∈ Icc s d) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    |(∫ x, u v x ∂ν v) - ∫ x, u w x ∂ν w| ≤
      ∫ t in s..d, ∫ x,
        |derivWithin (fun r => u r x) (Icc s d) t -
          laplacian (LeviCivita (g t)) (g t) (u t) x| ∂ν t := by
  dsimp only
  have hsd : s ≤ d := hv.1.trans hv.2
  rcases hsd.eq_or_lt with hsame | hsd'
  · subst d
    have hv' : v = s := le_antisymm hv.2 hv.1
    have hw' : w = s := le_antisymm hw.2 hw.1
    simp only [hv', hw', sub_self, abs_zero, intervalIntegral.integral_same, le_refl]
  let ν := fun t => conjugateKernelMeasure g K T p t
  let R := fun t x => derivWithin (fun r => u r x) (Icc s d) t -
    laplacian (LeviCivita (g t)) (g t) (u t) x
  let F := fun t => ∫ x, u t x ∂ν t
  let B := fun t => ∫ x, |R t x| ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hu).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime u hu.continuousOn
  have hBc : ContinuousOn B (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ hRc.abs
  have hBi := hBc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hB₀ (t : ℝ) : 0 ≤ B t := integral_nonneg (fun _ => abs_nonneg _)
  have hFd (t : ℝ) (ht : t ∈ Ioo s d) :
      HasDerivAt F (∫ x, R t x ∂ν t) t := by
    have hV : Ioo s d ⊆ Ioo a T := fun r hr => ⟨has.trans_lt hr.1, hr.2.trans hdT⟩
    have hh := conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo hV ht hTb p
      (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    apply hh.congr_deriv
    simp only [R, ν, sliceLaplacian, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hordered {v w : ℝ} (hv : v ∈ Icc s d) (hw : w ∈ Icc s d) (hvw : v ≤ w) :
      |F w - F v| ≤ ∫ t in s..d, B t := by
    have hsub : Icc v w ⊆ Icc s d := Icc_subset_Icc hv.1 hw.2
    have hsubo : Ioo v w ⊆ Ioo s d := fun t ht =>
      ⟨hv.1.trans_lt ht.1, ht.2.trans_le hw.2⟩
    have hbound := norm_sub_le_integral_of_norm_deriv_le_of_le hvw
      (hFc.mono hsub) (fun t ht => (hFd t (hsubo ht)).differentiableAt.differentiableWithinAt)
      (Filter.Eventually.of_forall (fun t ht => by
        rw [(hFd t (hsubo ht)).deriv, Real.norm_eq_abs]
        exact abs_integral_le_integral_abs))
      ((hBc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hvw)
    have hwhole := intervalIntegral.integral_mono_interval hv.1 hvw hw.2
      (Filter.Eventually.of_forall hB₀) hBi
    have hbound' : |F w - F v| ≤ ∫ t in v..w, B t := by
      simpa only [Real.norm_eq_abs] using hbound
    exact hbound'.trans hwhole
  change |F v - F w| ≤ ∫ t in s..d, B t
  rcases le_total v w with hvw | hwv
  · rw [abs_sub_comm]
    exact hordered hv hw hvw
  · exact hordered hw hv hwv

end RicciFlow.Analysis.Heat.Evolving

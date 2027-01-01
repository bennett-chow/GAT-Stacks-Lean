/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AbsoluteResidualIntegral
import RicciFlow.Analysis.Heat.Evolving.HeatResidualRestriction
import RicciFlow.Analysis.Parabolic.HeatResidualDifference

/-! # Original heat residual controls deviation from its actual heat evolution

The actual kernel smooths smooth initial data through the initial face.
Integrated scalar Kato therefore applies directly to the difference. All
residuals retain the original closed band, and no Ricci equation is needed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth original test differs from the actual evolution of its initial
trace by at most its original-band spacetime L1 heat residual. -/
theorem conjugate_integral_abs_sub_kernelEvolution_le_heat_residual
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b) (p : M)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    (∫ x, |u d x - kernelEvolution g K s (u s) d x|
      ∂conjugateKernelMeasure g K T p d) ≤
      ∫ t in s..d, ∫ x,
        |derivWithin (fun r => u r x) (Icc s d) t - sliceLaplacian g t (u t) x|
        ∂conjugateKernelMeasure g K T p t := by
  rcases hsd.eq_or_lt with rfl | hsd
  · simp only [kernelEvolution_self, sub_self, abs_zero, integral_zero,
      intervalIntegral.integral_same, le_refl]
  let ν := fun t => conjugateKernelMeasure g K T p t
  let H := kernelEvolution g K s (u s)
  let w := fun t x => u t x - H t x
  have hsb : s < b := hsd.trans (hdT.trans_le hTb)
  have hus : ContMDiff I 𝓘(ℝ) ∞ (u s) := hu.comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨⟨le_rfl, hsd.le⟩, mem_univ x⟩)
  have hH := hK.solvesContinuousData s ⟨has, hsb⟩ (u s) hus.continuous
  have hHs := (hK.smoothInitial s ⟨has, hsb⟩ (u s) hus).mono
    (prod_mono (Icc_subset_Icc le_rfl (hdT.le.trans hTb)) Subset.rfl)
  have hws : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry w) (Icc s d ×ˢ univ) := hu.sub hHs
  have hh := conjugate_integral_abs_le_initial_add_heat_residual hK hg has hsd.le
    hdT hTb p w hws
  have heq : (∫ r in s..d, ∫ x,
      |derivWithin (fun t => w t x) (Icc s d) r - sliceLaplacian g r (w r) x| ∂ν r) =
      ∫ r in s..d, ∫ x,
        |derivWithin (fun t => u t x) (Icc s d) r - sliceLaplacian g r (u r) x| ∂ν r := by
    apply intervalIntegral.integral_congr_Ioo_of_le hsd.le
    intro r hr
    apply integral_congr_ae
    filter_upwards with x
    have huSpatial : ContMDiff I 𝓘(ℝ) ∞ (u r) := hu.comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨⟨hr.1.le, hr.2.le⟩, mem_univ y⟩)
    have hHSpatial : ContMDiff I 𝓘(ℝ) ∞ (H r) := hHs.comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨⟨hr.1.le, hr.2.le⟩, mem_univ y⟩)
    have hut : DifferentiableAt ℝ (fun t => u t x) r :=
      ((hu.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun t ht => ⟨ht, mem_univ x⟩)).contDiffOn.contDiffAt
          (Icc_mem_nhds hr.1 hr.2)).differentiableAt (by simp)
    have hHt := hH.equation r ⟨hr.1, hr.2.trans_le (hdT.le.trans hTb)⟩ x
    have hres := heat_residual_sub_linear_time (g r) u H huSpatial hHSpatial
      hut hHt.differentiableAt 0 0
    have hHder : deriv (fun t => H t x) r = sliceLaplacian g r (H r) x := hHt.deriv
    simp only [zero_mul, sub_zero, add_zero] at hres
    rw [hHder] at hres
    simp only [sliceLaplacian, sub_self, sub_zero] at hres
    dsimp only [w, sliceLaplacian]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    exact congrArg abs hres
  rw [heq] at hh
  simpa only [w, H, kernelEvolution_self, sub_self, abs_zero, integral_zero, zero_add] using hh

/-- The actual later-band deviation is bounded by its time length times
one original-band residual integral. This is the heat-semigroup error
appearing in the transformation's clipped-band estimate. -/
theorem conjugate_deviation_band_le_length_mul_heat_residual
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s c d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsc : s ≤ c) (hcd : c ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    (∫ t in c..d, ∫ x, |u t x - kernelEvolution g K s (u s) t x|
      ∂conjugateKernelMeasure g K T p t) ≤
      (d - c) * (∫ t in s..d, ∫ x,
        |derivWithin (fun r => u r x) (Icc s d) t - sliceLaplacian g t (u t) x|
        ∂conjugateKernelMeasure g K T p t) := by
  have hsd : s ≤ d := hsc.trans hcd
  rcases hsd.eq_or_lt with hsame | hsd
  · have hcs : c = s := le_antisymm (hcd.trans hsame.symm.le) hsc
    subst d
    subst c
    simp only [intervalIntegral.integral_same, sub_self, zero_mul, le_refl]
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun t => ∫ x, |u t x - kernelEvolution g K s (u s) t x| ∂ν t
  let D := ∫ t in s..d, ∫ x,
    |derivWithin (fun r => u r x) (Icc s d) t - sliceLaplacian g t (u t) x| ∂ν t
  have hpoint (t : ℝ) (ht : t ∈ Icc c d) : F t ≤ D := by
    have hst : s ≤ t := hsc.trans ht.1
    have hh := conjugate_integral_abs_sub_kernelEvolution_le_heat_residual hK hg has hst
      (ht.2.trans_lt hdT) hTb p u (hu.mono (prod_mono
        (Icc_subset_Icc le_rfl ht.2) Subset.rfl))
    have hm := integral_abs_heat_residualWithin_mono_subband hK hg has le_rfl hst ht.2
      hdT hTb p u hu
    exact hh.trans hm
  have hsb : s < b := hsd.trans (hdT.trans_le hTb)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ (u s) := hu.comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨⟨le_rfl, hsd.le⟩, mem_univ x⟩)
  have hus : Continuous (u s) := hφ.continuous
  have hH := hK.solvesContinuousData s ⟨has, hsb⟩ (u s) hus
  have hF : ContinuousOn F (Icc c d) := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans hdT)) hTb p
    (Icc_subset_Icc (has.trans hsc) hdT.le) _
    ((hu.continuousOn.mono (prod_mono (Icc_subset_Icc hsc le_rfl) Subset.rfl)).sub
      (hH.continuous.mono (prod_mono
        (Icc_subset_Icc hsc (hdT.le.trans hTb)) Subset.rfl))).abs
  have hh := intervalIntegral.integral_mono_on hcd
    (hF.intervalIntegrable_of_Icc (μ := volume) hcd) intervalIntegrable_const hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at hh
  exact hh
end RicciFlow.Analysis.Heat.Evolving

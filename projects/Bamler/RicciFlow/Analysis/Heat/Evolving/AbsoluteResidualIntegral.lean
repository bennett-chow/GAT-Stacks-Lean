/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.MeanVariation
import RicciFlow.Analysis.Parabolic.SmoothAbsoluteResidual

/-! # Conjugate L1 growth controlled by the actual heat residual

Smooth absolute-value approximations prove the integrated Kato inequality
on the original closed time band, without differentiating absolute value
at zero or extending the test function to the kernel pole.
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

/-- The conjugate L1 norm can grow by at most the spacetime L1 heat
residual. The actual original closed band and both endpoint traces are
used. No Ricci-flow equation or entropy hypothesis is required. -/
theorem conjugate_integral_abs_le_initial_add_heat_residual
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    (∫ x, |u d x| ∂conjugateKernelMeasure g K T p d) ≤
      (∫ x, |u s x| ∂conjugateKernelMeasure g K T p s) +
        ∫ t in s..d, ∫ x,
          |derivWithin (fun r => u r x) (Icc s d) t - sliceLaplacian g t (u t) x|
          ∂conjugateKernelMeasure g K T p t := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same, add_zero, le_refl]
  let ν := fun t => conjugateKernelMeasure g K T p t
  let R := fun t x => derivWithin (fun r => u r x) (Icc s d) t -
    sliceLaplacian g t (u t) x
  let B := fun t => ∫ x, |R t x| ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hu).continuousOn
  have hBc : ContinuousOn B (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ hRc.abs
  have hprob (t : ℝ) (ht : t ∈ Icc s d) : IsProbabilityMeasure (ν t) :=
    hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
  have hi (t : ℝ) (ht : t ∈ Icc s d) {f : M → ℝ} (hf : Continuous f) :
      Integrable f (ν t) := by
    let := hprob t ht
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, |u d x| ∂ν d) ≤ (∫ x, |u s x| ∂ν s) + ∫ t in s..d, B t
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε / 2
  have hη : 0 < η := div_pos hε (by norm_num)
  let ψ := fun t x => Real.smoothAbs η (u t x)
  let F := fun t => ∫ x, ψ t x ∂ν t
  let Rψ := fun t x => derivWithin (fun r => ψ r x) (Icc s d) t -
    sliceLaplacian g t (ψ t) x
  have hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry ψ) (Icc s d ×ˢ univ) :=
    (Real.smoothAbs.contDiff η).contMDiff.comp_contMDiffOn hu
  have hRψc : ContinuousOn (Function.uncurry Rψ) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hψ).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime ψ hψ.continuousOn
  have hFd (t : ℝ) (ht : t ∈ Ioo s d) :
      HasDerivAt F (∫ x, Rψ t x ∂ν t) t := by
    have hh := conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo
      (fun r (hr : r ∈ Ioo s d) => ⟨has.trans_lt hr.1, hr.2.trans hdT⟩) ht hTb p
      (ψ := ψ) (hψ.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    apply hh.congr_deriv
    simp only [Rψ, ν, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hbound (t : ℝ) (ht : t ∈ Ioo s d) : (∫ x, Rψ t x ∂ν t) ≤ B t := by
    have htt : t ∈ Icc s d := Ioo_subset_Icc_self ht
    apply integral_mono (hi t htt (continuousOn_univ.mp (hRψc.uncurry_left t htt)))
      (hi t htt (continuousOn_univ.mp (hRc.uncurry_left t htt)).abs)
    intro x
    have hsp : ContMDiff I 𝓘(ℝ) ∞ (u t) := by
      rw [← contMDiffOn_univ]
      exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun y _ => ⟨htt, mem_univ y⟩)
    have htm : DifferentiableAt ℝ (fun r => u r x) t :=
      ((hu.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun r hr => ⟨hr, mem_univ x⟩)).contDiffOn.contDiffAt
          (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
    dsimp only [Rψ, R, ψ, sliceLaplacian]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact heat_residual_smoothAbs_le (g t) u hη x (hsp.of_le (by simp)) htm
  have hFTC := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hsd hFc
    (fun t ht => (hFd t ht).hasDerivWithinAt) (hBc.integrableOn_Icc) hbound
  have hds : d ∈ Icc s d := ⟨hsd, le_rfl⟩
  have hss : s ∈ Icc s d := ⟨le_rfl, hsd⟩
  have hlower : (∫ x, |u d x| ∂ν d) ≤ F d := by
    apply integral_mono (hi d hds (continuousOn_univ.mp (hu.continuousOn.uncurry_left d hds)).abs)
      (hi d hds (continuousOn_univ.mp (hψ.continuousOn.uncurry_left d hds)))
    intro x
    exact sub_nonneg.mp (Real.smoothAbs.sub_abs_mem_Icc hη (u d x)).1
  have hupper : F s ≤ (∫ x, |u s x| ∂ν s) + ε := by
    let := hprob s hss
    have hui := hi s hss (continuousOn_univ.mp (hu.continuousOn.uncurry_left s hss)).abs
    have hh := integral_mono
      (hi s hss (continuousOn_univ.mp (hψ.continuousOn.uncurry_left s hss)))
      (hui.add (integrable_const ε)) (fun x => show ψ s x ≤ |u s x| + ε from by
        have hb := (Real.smoothAbs.sub_abs_mem_Icc hη (u s x)).2
        dsimp only [ψ, η] at hb ⊢
        linarith only [hb])
    simp only [Pi.add_apply] at hh
    rw [integral_add hui (integrable_const ε)] at hh
    simpa only [integral_const, probReal_univ, one_smul] using hh
  linarith only [hFTC, hlower, hupper]

end RicciFlow.Analysis.Heat.Evolving

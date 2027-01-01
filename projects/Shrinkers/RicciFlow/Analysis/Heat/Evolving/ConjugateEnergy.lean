/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Analysis.Parabolic.HeatSquare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The square-energy identity against actual conjugate kernel measures

The residual uses derivatives within the original closed band. No extension
of the test beyond that band, Ricci equation, or sign of the test is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact closed-band energy balance for a smooth signed test against
the actual terminal kernel. Spatial and time integrability are derived.
The time band may be degenerate, and its initial endpoint may equal the
initial endpoint of the kernel's slab. -/
theorem conjugate_square_energy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    (∫ x, u d x ^ 2 ∂ν d) +
        2 * (∫ t in s..d, ∫ x, normGradSqFun (g t) (u t) x ∂ν t) =
      (∫ x, u s x ^ 2 ∂ν s) +
        2 * (∫ t in s..d, ∫ x, u t x *
          (derivWithin (fun r => u r x) (Icc s d) t -
            laplacian (LeviCivita (g t)) (g t) (u t) x) ∂ν t) := by
  dsimp only
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp
  let ν := fun t => conjugateKernelMeasure g K T p t
  let R := fun t x => derivWithin (fun r => u r x) (Icc s d) t -
    laplacian (LeviCivita (g t)) (g t) (u t) x
  let F := fun t => ∫ x, u t x ^ 2 ∂ν t
  let G := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂ν t
  let P := fun t => ∫ x, u t x * R t x ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hu).continuousOn
  have hGc₀ : ContinuousOn
      (fun z : ℝ × M => normGradSqFun (g z.1) (u z.1) z.2) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hu).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ (hu.continuousOn.pow 2)
  have hGc : ContinuousOn G (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ hGc₀
  have hPc : ContinuousOn P (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ (hu.continuousOn.mul hRc)
  have hi (t : ℝ) (ht : t ∈ Icc s d) {f : ℝ → M → ℝ}
      (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) : Integrable (f t) (ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hc : Continuous (f t) := hf.comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFd (t : ℝ) (ht : t ∈ Ioo s d) : HasDerivAt F (2 * P t - 2 * G t) t := by
    have hV : Ioo s d ⊆ Ioo a T := fun r hr =>
      ⟨has.trans_lt hr.1, hr.2.trans hdT⟩
    have hui := hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hd := conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo hV ht hTb p
      (ψ := fun r x => u r x ^ 2) (hui.pow 2)
    apply hd.congr_deriv
    calc
      _ = ∫ x, 2 * (u t x * R t x) - 2 * normGradSqFun (g t) (u t) x ∂ν t := by
        apply integral_congr_ae
        filter_upwards with x
        have hut : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry u) (t, x) :=
          (hui.contMDiffAt
            ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (by simp)
        change deriv (fun r => u r x ^ 2) t -
          laplacian (LeviCivita (g t)) (g t) (fun y => u t y ^ 2) x = _
        rw [heat_residual_sq_at (g t) hut]
        dsimp only [R]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
        ring
      _ = 2 * P t - 2 * G t := by
        rw [integral_sub ((hi t (Ioo_subset_Icc_self ht)
          (f := fun r y => u r y * R r y) (hu.continuousOn.mul hRc)).const_mul 2)
          ((hi t (Ioo_subset_Icc_self ht)
            (f := fun r y => normGradSqFun (g r) (u r) y) hGc₀).const_mul 2),
          integral_const_mul, integral_const_mul]
  have hPi := hPc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hGi := hGc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsd hFc hFd
    ((hPi.const_mul 2).sub (hGi.const_mul 2))
  rw [intervalIntegral.integral_sub (hPi.const_mul 2) (hGi.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFTC
  change F d + 2 * (∫ t in s..d, G t) = F s + 2 * (∫ t in s..d, P t)
  linarith only [hFTC]

end RicciFlow.Analysis.Heat.Evolving

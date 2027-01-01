/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Analysis.Parabolic.HeatNaturalPower
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Exact higher-power energy identities against the actual conjugate kernel -/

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

/-- Exact conjugate moment derivative for a signed heat solution at an
interior time. The solution is needed only on its original open band. -/
theorem conjugate_heat_pow_add_two_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d t T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d ≤ T) (hTb : T ≤ b) (ht : t ∈ Ioo s d)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (hheat : ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian g t (u t) x) t) (n : ℕ) :
    HasDerivAt (fun r => ∫ x, u r x ^ (n + 2) ∂conjugateKernelMeasure g K T p r)
      (-(n + 2 : ℝ) * (n + 1) *
        ∫ x, u t x ^ n * normGradSqFun (g t) (u t) x
          ∂conjugateKernelMeasure g K T p t) t := by
  have hV : Ioo s d ⊆ Ioo a T := fun q hq => ⟨has.trans_lt hq.1, hq.2.trans_le hdT⟩
  have hd := conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo hV ht hTb p
    (ψ := fun q x => u q x ^ (n + 2)) (hu.pow (n + 2))
  apply hd.congr_deriv
  calc
    _ = ∫ x, (-(n + 2 : ℝ) * (n + 1)) *
        (u t x ^ n * normGradSqFun (g t) (u t) x)
        ∂conjugateKernelMeasure g K T p t := by
      apply integral_congr_ae
      filter_upwards with x
      have hut : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry u) (t, x) :=
        (hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
          ⟨ht, mem_univ x⟩)).of_le (by simp)
      change deriv (fun q => u q x ^ (n + 2)) t -
        laplacian (LeviCivita (g t)) (g t) (fun y => u t y ^ (n + 2)) x = _
      rw [heat_residual_pow_add_two_at (g t) hut n, (hheat x).deriv]
      dsimp only [sliceLaplacian]
      ring
    _ = _ := integral_const_mul _ _

/-- Closed-band higher-power energy balance for a signed heat solution.
Both endpoints, coincident times and a terminal endpoint at the kernel
pole are included. No extension beyond the original band is required. -/
theorem conjugate_heat_pow_add_two_energy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d ≤ T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hheat : ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x)
      (sliceLaplacian g t (u t) x) t) (n : ℕ) :
    (∫ x, u d x ^ (n + 2) ∂conjugateKernelMeasure g K T p d) +
      (n + 2 : ℝ) * (n + 1) *
        (∫ t in s..d, ∫ x, u t x ^ n * normGradSqFun (g t) (u t) x
          ∂conjugateKernelMeasure g K T p t) =
      ∫ x, u s x ^ (n + 2) ∂conjugateKernelMeasure g K T p s := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp
  let F := fun t => ∫ x, u t x ^ (n + 2) ∂conjugateKernelMeasure g K T p t
  let G := fun t => ∫ x, u t x ^ n * normGradSqFun (g t) (u t) x
    ∂conjugateKernelMeasure g K T p t
  let C := (n + 2 : ℝ) * (n + 1)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT⟩
  have haT := has.trans_lt (hsd'.trans_le hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hGc₀ : ContinuousOn (fun z : ℝ × M =>
      u z.1 z.2 ^ n * normGradSqFun (g z.1) (u z.1) z.2) (Icc s d ×ˢ univ) :=
    (hu.continuousOn.pow n).mul
      (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hu).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _
      (hu.continuousOn.pow (n + 2))
  have hGc : ContinuousOn G (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ hGc₀
  have hFd (t : ℝ) (ht : t ∈ Ioo s d) : HasDerivAt F (-C * G t) t := by
    simpa only [F, G, C, neg_mul] using conjugate_heat_pow_add_two_hasDerivAt
      hK hg has hdT hTb ht p u (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
      (hheat t ht) n
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsd hFc hFd
    ((hGc.intervalIntegrable_of_Icc (μ := volume) hsd).const_mul (-C))
  rw [intervalIntegral.integral_const_mul] at hFTC
  change F d + C * (∫ t in s..d, G t) = F s
  linarith only [hFTC]

end RicciFlow.Analysis.Heat.Evolving

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.HessianEnergy
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Exact conjugate-kernel gradient dissipation on a closed band

The Bochner cancellation for actual Ricci flow gives the Hessian energy
without requiring a smooth extension of the heat solution to the terminal
pole. This is the unweighted starting point in Bamler III
`Prop_properties_splitting_map`. Compare MSM293 Chapter 6,
`eq: grad est unif heat RF`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact gradient/Hessian energy balance for a heat solution on its
original closed band. The heat equation is needed only in the interior;
both endpoint gradient energies are the actual continuous traces. -/
theorem conjugate_heat_gradient_energy
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hflow : Ioo s d ⊆ J.regular) (hcarrier : Icc s d ⊆ J.carrier)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hheat : ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x)
      (sliceLaplacian S.base.metric t (u t) x) t) :
    (∫ x, normGradSqFun (S.base.metric d) (u d) x
        ∂conjugateKernelMeasure S.base.metric K T p d) +
      2 * (∫ t in s..d, ∫ x, normSq0S (S.base.metric t) x 2
        (hessTensorAt (S.base.metric t) (u t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t) =
      ∫ x, normGradSqFun (S.base.metric s) (u s) x
        ∂conjugateKernelMeasure S.base.metric K T p s := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same, mul_zero, add_zero]
  let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
  let G := fun t x => normGradSqFun (S.base.metric t) (u t) x
  let F := fun t => ∫ x, G t x ∂ν t
  let H := fun t => ∫ x, normSq0S (S.base.metric t) x 2
    (hessTensorAt (S.base.metric t) (u t) x) ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hG := contMDiffOn_gradient_energy_of_joint_metric_within_normed S.base.metric hmetric hu
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT)) hTb p
      htime G hG.continuousOn
  have hHc : ContinuousOn H (Icc s d) :=
    hessian_energy_continuousOn S hS hK hg has hsd' hdT hTb hcarrier p u hu
  have hui := hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hFd (t : ℝ) (ht : t ∈ Ioo s d) : HasDerivAt F (-2 * H t) t := by
    have hd := conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo
      (fun r (hr : r ∈ Ioo s d) => ⟨has.trans_lt hr.1, hr.2.trans hdT⟩) ht hTb p (ψ := G)
      (hG.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    apply hd.congr_deriv
    calc
      _ = ∫ x, -2 * normSq0S (S.base.metric t) x 2
          (hessTensorAt (S.base.metric t) (u t) x) ∂ν t := by
        apply integral_congr_ae
        filter_upwards with x
        have hb := heat_gradient_sq_evolution hg has (hdT.le.trans hTb) u hui ht (hheat t ht) x
        let v := gradientFun (S.base.metric t) (u t) x
        have hm := metricDerivAt S hS ⟨t, hflow ht⟩ x v v
        change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) x (vec2 v v)) t at hm
        have he : deriv (fun r => (S.base.metric r).inner x v v) t =
            -2 * ricciTensor (S.base.metric t) x v v := by
          simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using hm.deriv
        change deriv (fun r => G r x) t - sliceLaplacian S.base.metric t (G t) x = _
        change deriv (fun r => G r x) t - sliceLaplacian S.base.metric t (G t) x =
          -2 * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x) -
            (deriv (fun r => (S.base.metric r).inner x v v) t +
              2 * ricciTensor (S.base.metric t) x v v) at hb
        rw [he] at hb
        linarith only [hb]
      _ = -2 * H t := integral_const_mul _ _
  have hi := hHc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsd hFc hFd (hi.const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at hFTC
  change F d + 2 * (∫ t in s..d, H t) = F s
  linarith only [hFTC]

/-- The gradient energy of an actual heat solution is nonincreasing
through both faces of its original time band. -/
theorem conjugate_heat_gradient_energy_antitoneOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b)
    (hflow : Ioo s d ⊆ J.regular) (hcarrier : Icc s d ⊆ J.carrier)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hheat : ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x)
      (sliceLaplacian S.base.metric t (u t) x) t) :
    AntitoneOn (fun t => ∫ x, normGradSqFun (S.base.metric t) (u t) x
      ∂conjugateKernelMeasure S.base.metric K T p t) (Icc s d) := by
  intro c hc e he hce
  have hsub : Icc c e ⊆ Icc s d := Icc_subset_Icc hc.1 he.2
  have hsubi : Ioo c e ⊆ Ioo s d := Ioo_subset_Ioo hc.1 he.2
  have hh := conjugate_heat_gradient_energy S hS hK hg (has.trans hc.1) hce
    (he.2.trans_lt hdT) hTb (hsubi.trans hflow) (hsub.trans hcarrier) p u
    (hu.mono (prod_mono hsub Subset.rfl)) (fun t ht => hheat t (hsubi ht))
  have hH : 0 ≤ ∫ t in c..e, ∫ x, normSq0S (S.base.metric t) x 2
      (hessTensorAt (S.base.metric t) (u t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t :=
    intervalIntegral.integral_nonneg hce (fun t _ => integral_nonneg (fun x =>
      normSq0S_nonneg (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x)))
  linarith only [hh, hH]

end DifferentialGeometry.PDE.RicciFlow

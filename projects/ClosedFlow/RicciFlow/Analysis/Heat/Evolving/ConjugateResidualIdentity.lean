/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The exact closed-window conjugate residual identity

The derivative stays on the original, possibly larger, closed smoothness band.
This permits a single ordinary slicing charge on every stopping subwindow.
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

/-- Moving conjugate expectation is the exact integral of the heat residual
on each admitted window. The within derivative uses the given larger band,
including the two faces of the smaller window. -/
theorem conjugate_integral_heat_residual_eq_sub
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T l r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (hlr : l < r) (hband : Icc l r ⊆ Icc a b) (hsub : Icc s d ⊆ Icc l r)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry u) (Icc l r ×ˢ univ)) :
    (∫ t in s..d, ∫ x,
      derivWithin (fun v => u v x) (Icc l r) t - sliceLaplacian g t (u t) x
        ∂conjugateKernelMeasure g K T p t) =
      (∫ x, u d x ∂conjugateKernelMeasure g K T p d) -
        ∫ x, u s x ∂conjugateKernelMeasure g K T p s := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let R := fun t x => derivWithin (fun v => u v x) (Icc l r) t -
    sliceLaplacian g t (u t) x
  let F := fun t => ∫ x, u t x ∂ν t
  let G := fun t => ∫ x, R t x ∂ν t
  have htime : Icc s d ⊆ Icc a T := Icc_subset_Icc has hdT.le
  have haT : a < T := has.trans_lt (hsd.trans hdT)
  have hmetric := hg.contMDiffOn.mono (prod_mono hband Subset.rfl)
  have hRc := (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hlr)
    hmetric hu).continuousOn
  change ContinuousOn (Function.uncurry R) (Icc l r ×ˢ univ) at hRc
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime u
      (hu.continuousOn.mono (prod_mono hsub Subset.rfl))
  have hGc : ContinuousOn G (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime R
      (hRc.mono (prod_mono hsub Subset.rfl))
  have hFd (t : ℝ) (ht : t ∈ Ioo s d) : HasDerivAt F (G t) t := by
    have hV : Ioo s d ⊆ Ioo a T := fun v hv =>
      ⟨has.trans_lt hv.1, hv.2.trans hdT⟩
    have hui := hu.mono (prod_mono (Ioo_subset_Icc_self.trans hsub) Subset.rfl)
    have hd := conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo
      hV ht hTb p hui
    apply hd.congr_deriv
    apply integral_congr_ae
    filter_upwards with x
    have hlarge : t ∈ Ioo l r := by
      have hs := hsub (left_mem_Icc.mpr hsd.le)
      have hd := hsub (right_mem_Icc.mpr hsd.le)
      exact ⟨hs.1.trans_lt ht.1, ht.2.trans_le hd.2⟩
    change deriv (fun v => u v x) t - _ = derivWithin (fun v => u v x) (Icc l r) t - _
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hlarge.1 hlarge.2)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsd.le hFc hFd
    (hGc.intervalIntegrable_of_Icc (μ := volume) hsd.le)
end RicciFlow.Analysis.Heat.Evolving

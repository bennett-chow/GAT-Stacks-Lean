/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientPairing
import RicciFlow.Geometry.Flow.RicciFlow.HessianEnergy
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import RicciFlow.Analysis.Heat.Evolving.AbsoluteResidualTimeSlice

/-! # Time-slice gradient pairing errors from an earlier average and Hessian energy -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual mixed gradient error at a later time is bounded by its
average on an earlier window plus the two Hessian energies on the original
band. No entropy, gradient bound or extension to the kernel pole is assumed. -/
theorem conjugate_gradient_pairing_abs_le_average_add_hessian
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T c e t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b)
    (hflow : Ioo s d ⊆ J.regular) (hcarrier : Icc s d ⊆ J.carrier)
    (p : M) (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ))
    (hheat_u : ∀ q ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x)
      (sliceLaplacian S.base.metric q (u q) x) q)
    (hheat_v : ∀ q ∈ Ioo s d, ∀ x, HasDerivAt (fun r => v r x)
      (sliceLaplacian S.base.metric q (v q) x) q)
    (hsc : s ≤ c) (hce : c < e) (het : e ≤ t) (htd : t ≤ d) (κ : ℝ) :
    let ν := fun q => conjugateKernelMeasure S.base.metric K T p q
    let P := fun q x => (S.base.metric q).inner x
      (gradientFun (S.base.metric q) (u q) x) (gradientFun (S.base.metric q) (v q) x) - κ
    (∫ x, |P t x| ∂ν t) ≤ (∫ q in c..e, ∫ x, |P q x| ∂ν q) / (e - c) +
      (∫ q in s..d, ∫ x, normSq0S (S.base.metric q) x 2
        (hessTensorAt (S.base.metric q) (u q) x) ∂ν q) +
      ∫ q in s..d, ∫ x, normSq0S (S.base.metric q) x 2
        (hessTensorAt (S.base.metric q) (v q) x) ∂ν q := by
  let g := S.base.metric
  let ν := fun q => conjugateKernelMeasure g K T p q
  let P := fun q x => (g q).inner x (gradientFun (g q) (u q) x) (gradientFun (g q) (v q) x)
  let W := fun q x => P q x - κ
  let R := fun q x => derivWithin (fun r => W r x) (Icc s d) q - sliceLaplacian g q (W q) x
  let H := fun (w : ℝ → M → ℝ) q x => normSq0S (g q) x 2 (hessTensorAt (g q) (w q) x)
  have hsd : s < d := hsc.trans_lt (hce.trans_le (het.trans htd))
  have htime : Icc s d ⊆ Icc a T := fun q hq => ⟨has.trans hq.1, hq.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hP : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry P) (Icc s d ×ˢ univ) :=
    gradient_pairing_contMDiffOn_family g hmetric u v hu hv
  have hW : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry W) (Icc s d ×ˢ univ) :=
    hP.sub contMDiffOn_const
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd) hmetric hW).continuousOn
  have hHc (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ)) :
      ContinuousOn (Function.uncurry (H w)) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd) hmetric
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) w hw
  have hm {f : ℝ → M → ℝ}
      (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      IntervalIntegrable (fun q => ∫ x, f q x ∂ν q) volume s d :=
    (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans hdT)) hTb p
      htime f hf).intervalIntegrable_of_Icc hsd.le
  have hi {f : ℝ → M → ℝ}
      (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) (q : ℝ)
      (hq : q ∈ Icc s d) : Integrable (f q) (ν q) := by
    let := hK.isProbabilityMeasure_conjugate (htime hq).1 (htime hq).2 hTb p
    exact (hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hq, mem_univ x⟩)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hRi := hm (f := fun q x => |R q x|) hRc.abs
  have hUi := hm (hHc u hu)
  have hVi := hm (hHc v hv)
  have hres : (∫ q in s..d, ∫ x, |R q x| ∂ν q) ≤
      (∫ q in s..d, ∫ x, H u q x ∂ν q) + ∫ q in s..d, ∫ x, H v q x ∂ν q := by
    rw [← intervalIntegral.integral_add hUi hVi]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hsd.le hRi (hUi.add hVi)
    intro q hq
    rw [← integral_add (hi (hHc u hu) q (Ioo_subset_Icc_self hq))
      (hi (hHc v hv) q (Ioo_subset_Icc_self hq))]
    apply integral_mono (hi (f := fun q x => |R q x|) hRc.abs q (Ioo_subset_Icc_self hq))
      ((hi (hHc u hu) q (Ioo_subset_Icc_self hq)).add
        (hi (hHc v hv) q (Ioo_subset_Icc_self hq)))
    intro x
    have hPs : ContMDiff I 𝓘(ℝ) ∞ (P q) := contMDiffOn_univ.mp
      (hP.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun y _ => ⟨Ioo_subset_Icc_self hq, mem_univ y⟩))
    have hPt : DifferentiableAt ℝ (fun r => P r x) q :=
      ((hP.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun r hr => ⟨hr, mem_univ x⟩)).contDiffOn.contDiffAt
          (Icc_mem_nhds hq.1 hq.2)).differentiableAt (by simp)
    have he : R q x = deriv (fun r => P r x) q - sliceLaplacian g q (P q) x := by
      dsimp only [R, W, sliceLaplacian]
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hq.1 hq.2),
        (hPt.hasDerivAt.sub_const κ).deriv,
        laplacian_sub_const _ _ κ (hPs.mdifferentiable (by simp))]
    change |R q x| ≤ H u q x + H v q x
    rw [he]
    exact heat_gradient_pairing_residual_abs_le S hS hg has (hdT.le.trans hTb) hflow u v
      (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
      (hv.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) hq (hheat_u q hq) (hheat_v q hq) x
  have hb := conjugate_integral_abs_le_time_average_add_heat_residual hK hg has hdT hTb p W hW
    hsc hce het htd
  exact hb.trans (by dsimp only [R] at hres; dsimp only; linarith only [hres])

end DifferentialGeometry.PDE.RicciFlow

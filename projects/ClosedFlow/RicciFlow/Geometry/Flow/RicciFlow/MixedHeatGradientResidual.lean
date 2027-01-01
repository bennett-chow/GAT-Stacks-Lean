/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientPairing
import RicciFlow.Geometry.Flow.RicciFlow.HessianEnergy
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import RicciFlow.MeasureTheory.Integral.SqrtProducts

/-! # Mixed heat-gradient residual with product Hessian energy

The mixed-Hessian Cauchy–Schwarz estimate in Bamler III,
arXiv:2009.03243v2, `Lem_transformation_estimates`, immediately following
`eq_square_h_Psi`, is obtained for the actual gradient pairing and original
conjugate kernel. Closed-band joint smoothness supplies integrability;
only the interior heat equations enter the mixed evolution identity.
-/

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
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The absolute mixed residual over a closed time band is bounded by twice
 the product of the square roots of the two actual Hessian energies.
 The zero-length band and either zero energy are included. -/
theorem mixed_heatGradient_residual_integral_le [I.Boundaryless] :
  ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J), IsSolutionOn S →
    ∀ {a B s d T : ℝ} {K : KernelFunction M},
    IsEvolvingHeatKernel S.base.metric a B K →
    MetricFamilyLocallySmoothOn S.base.metric a B →
    a ≤ s → s ≤ d → d < T → T ≤ B →
    Ioo s d ⊆ J.regular → Icc s d ⊆ J.carrier →
    ∀ (p : M) (u v : ℝ → M → ℝ),
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ) →
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ) →
    (∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x)
      (sliceLaplacian S.base.metric t (u t) x) t) →
    (∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => v r x)
      (sliceLaplacian S.base.metric t (v t) x) t) →
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let P := fun t x => (g t).inner x (gradientFun (g t) (u t) x)
      (gradientFun (g t) (v t) x)
    (∫ t in s..d, ∫ x,
      |derivWithin (fun r => P r x) (Icc s d) t - sliceLaplacian g t (P t) x| ∂ν t) ≤
      2 * Real.sqrt (∫ t in s..d, ∫ x,
        normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x) ∂ν t) *
        Real.sqrt (∫ t in s..d, ∫ x,
          normSq0S (g t) x 2 (hessTensorAt (g t) (v t) x) ∂ν t) := by
  intro J S hS a B s d T K hK hg has hsd hdT hTB hflow hcarrier p u v hu hv hheat_u hheat_v
  rcases eq_or_lt_of_le hsd with rfl | hsd'
  · simp only [intervalIntegral.integral_same, Real.sqrt_zero, mul_zero, le_refl]
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let P := fun t x => (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (v t) x)
  let R := fun t x => derivWithin (fun r => P r x) (Icc s d) t - sliceLaplacian g t (P t) x
  let H₂ := fun (w : ℝ → M → ℝ) t x => normSq0S (g t) x 2 (hessTensorAt (g t) (w t) x)
  let A := fun t => ∫ x, H₂ u t x ∂ν t
  let C := fun t => ∫ x, H₂ v t x ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTB)) Subset.rfl)
  have hP : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry P) (Icc s d ×ˢ univ) :=
    gradient_pairing_contMDiffOn_family g hmetric u v hu hv
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hP).continuousOn
  have hHc (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ)) :
      ContinuousOn (Function.uncurry (H₂ w)) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd') hmetric
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) w hw
  have hm {f : ℝ → M → ℝ}
      (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd'.trans hdT)) hTB p
      htime f hf
  have hi {f : ℝ → M → ℝ}
      (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) (t : ℝ)
      (ht : t ∈ Icc s d) : Integrable (f t) (ν t) := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTB p
    exact (hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hAc : ContinuousOn A (Icc s d) := hm (hHc u hu)
  have hCc : ContinuousOn C (Icc s d) := hm (hHc v hv)
  have hA0 (t : ℝ) : 0 ≤ A t := integral_nonneg (fun x => normSq0S_nonneg _ _ _ _)
  have hC0 (t : ℝ) : 0 ≤ C t := integral_nonneg (fun x => normSq0S_nonneg _ _ _ _)
  have hGi : IntervalIntegrable (fun t => Real.sqrt (A t) * Real.sqrt (C t)) volume s d := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hsd, Pi.mul_def] using hAc.sqrt.mul hCc.sqrt
  have hRi : IntervalIntegrable (fun t => ∫ x, |R t x| ∂ν t) volume s d :=
    (hm (f := fun t x => |R t x|) hRc.abs).intervalIntegrable_of_Icc hsd
  have hpoint (t : ℝ) (ht : t ∈ Ioo s d) :
      (∫ x, |R t x| ∂ν t) ≤ 2 * (Real.sqrt (A t) * Real.sqrt (C t)) := by
    have hprod : ContinuousOn
        (fun z : ℝ × M => Real.sqrt (H₂ u z.1 z.2) * Real.sqrt (H₂ v z.1 z.2))
        (Icc s d ×ˢ univ) := (hHc u hu).sqrt.mul (hHc v hv).sqrt
    have hpi := hi (f := fun t x => Real.sqrt (H₂ u t x) * Real.sqrt (H₂ v t x))
      hprod t (Ioo_subset_Icc_self ht)
    have hcs := integral_sqrt_mul_sqrt_le
      (hi (hHc u hu) t (Ioo_subset_Icc_self ht))
      (hi (hHc v hv) t (Ioo_subset_Icc_self ht))
      (fun x => normSq0S_nonneg _ _ _ _) (fun x => normSq0S_nonneg _ _ _ _)
    calc
      _ ≤ ∫ x, 2 * (Real.sqrt (H₂ u t x) * Real.sqrt (H₂ v t x)) ∂ν t := by
        apply integral_mono (hi (f := fun t x => |R t x|) hRc.abs t
          (Ioo_subset_Icc_self ht)) (hpi.const_mul 2)
        intro x
        dsimp only [R]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
        rw [heat_gradient_pairing_evolution S hS hg has (hdT.le.trans hTB) hflow u v
          (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
          (hv.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) ht
          (hheat_u t ht) (hheat_v t ht) x, abs_mul]
        simpa only [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
          mul_le_mul_of_nonneg_left
          (abs_inner0S_le (g t) x 2 (hessTensorAt (g t) (u t) x)
            (hessTensorAt (g t) (v t) x)) (show (0 : ℝ) ≤ 2 by norm_num)
      _ = 2 * ∫ x, Real.sqrt (H₂ u t x) * Real.sqrt (H₂ v t x) ∂ν t :=
        integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs (by norm_num)
  have hcs := integral_sqrt_mul_sqrt_le (μ := volume.restrict (Icc s d))
    hAc.integrableOn_Icc hCc.integrableOn_Icc hA0 hC0
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsd] at hcs
  change (∫ t in s..d, ∫ x, |R t x| ∂ν t) ≤
    2 * Real.sqrt (∫ t in s..d, A t) * Real.sqrt (∫ t in s..d, C t)
  calc
    _ ≤ ∫ t in s..d, 2 * (Real.sqrt (A t) * Real.sqrt (C t)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hsd hRi (hGi.const_mul 2) hpoint
    _ = 2 * ∫ t in s..d, Real.sqrt (A t) * Real.sqrt (C t) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcs (by norm_num)

end DifferentialGeometry.PDE.RicciFlow

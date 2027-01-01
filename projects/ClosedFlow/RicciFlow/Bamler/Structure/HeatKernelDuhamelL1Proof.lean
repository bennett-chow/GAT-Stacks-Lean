/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatHessianDefectProof
import RicciFlow.Analysis.Heat.Evolving.AbsoluteResidualIntegral

/-! # The `L¹` Duhamel estimate along conjugate heat kernel measures

Proof of the child `HeatKernelDuhamelL1Statement` (`RicciFlowHeatHessianDefectProof.lean`) of
Bamler III, Theorem 15.50. The real-valued estimate is the integrated Kato inequality
`conjugate_integral_abs_le_initial_add_heat_residual` (smoothed absolute values, then `ε → 0`);
here the three Bochner integrals are converted to lower Lebesgue integrals (all integrands are
continuous on a compact manifold and the measures are probabilities), and the within-derivative
on `[t₀, t₁]` agrees with the derivative at interior times.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`HeatKernelDuhamelL1Statement` holds.** -/
theorem heatKernelDuhamelL1 : HeatKernelDuhamelL1Statement.{u} E := by
  intro _ M _ _ _ _ _ g K a T p hg hK F t₀ t₁ hat₀ h01 ht₁T hF
  have : BorelSpace M := ⟨rfl⟩
  let R := fun t x => derivWithin (fun r => F r x) (Icc t₀ t₁) t -
    sliceLaplacian g t (F t) x
  have hmain := conjugate_integral_abs_le_initial_add_heat_residual hK hg hat₀ h01.le ht₁T
    le_rfl p F hF
  have htime : Icc t₀ t₁ ⊆ Icc a T := fun t ht => ⟨hat₀.trans ht.1, ht.2.trans ht₁T.le⟩
  have haT : a < T := hat₀.trans_lt (h01.trans ht₁T)
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (Icc t₀ t₁ ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc h01) hmetric hF).continuousOn
  have hBc : ContinuousOn (fun t => ∫ x, |R t x| ∂conjugateKernelMeasure g K T p t)
      (Icc t₀ t₁) :=
    hK.continuousOn_conjugate_moving_integral hg haT le_rfl p htime _ hRc.abs
  have hlin (t : ℝ) (ht : t ∈ Icc t₀ t₁) {f : M → ℝ} (hf : Continuous f) :
      ∫⁻ x, ENNReal.ofReal |f x| ∂conjugateKernelMeasure g K T p t =
        ENNReal.ofReal (∫ x, |f x| ∂conjugateKernelMeasure g K T p t) := by
    have : IsProbabilityMeasure (conjugateKernelMeasure g K T p t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 le_rfl p
    rw [ofReal_integral_eq_lintegral_ofReal
      (hf.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun x => abs_nonneg _)]
  have hslice (t : ℝ) (ht : t ∈ Icc t₀ t₁) : Continuous (F t) :=
    continuousOn_univ.mp (hF.continuousOn.uncurry_left t ht)
  have hRs (t : ℝ) (ht : t ∈ Icc t₀ t₁) : Continuous (R t) :=
    continuousOn_univ.mp (hRc.uncurry_left t ht)
  have ht₀m : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 h01.le
  have ht₁m : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 h01.le
  have hB0 : ∀ t, 0 ≤ ∫ x, |R t x| ∂conjugateKernelMeasure g K T p t := fun t =>
    integral_nonneg fun _ => abs_nonneg _
  have htimeint : ∫⁻ r in Ioo t₀ t₁, ∫⁻ x, ENNReal.ofReal |deriv (fun q => F q x) r -
        sliceLaplacian g r (F r) x| ∂conjugateKernelMeasure g K T p r =
      ENNReal.ofReal (∫ t in t₀..t₁, ∫ x, |R t x| ∂conjugateKernelMeasure g K T p t) := by
    rw [intervalIntegral.integral_of_le h01.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hBc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall hB0)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hR : ∀ x, deriv (fun q => F q x) r - sliceLaplacian g r (F r) x = R r x := fun x => by
      simp only [R, derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    simp only [hR]
    exact hlin r (Ioo_subset_Icc_self hr) (hRs r (Ioo_subset_Icc_self hr))
  rw [hlin t₁ ht₁m (hslice t₁ ht₁m), hlin t₀ ht₀m (hslice t₀ ht₀m), htimeint,
    ← ENNReal.ofReal_add (integral_nonneg fun _ => abs_nonneg _)
      (intervalIntegral.integral_nonneg h01.le fun t _ => hB0 t)]
  exact ENNReal.ofReal_le_ofReal hmain

end RicciFlow.Bamler.Structure

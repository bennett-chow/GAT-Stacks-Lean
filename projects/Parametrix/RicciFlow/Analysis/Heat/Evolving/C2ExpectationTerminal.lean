/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.C2ResidualContinuity
import RicciFlow.Analysis.Heat.Evolving.ClosedExpectationContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Terminal expectation duality with exactly the original integrability condition -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Closed continuous extensions of exactly the listed derivatives suffice
for the original absolute residual integrability condition. -/
theorem IsEvolvingHeatKernel.integrable_abs_heatTestResidual_of_closed_derivatives
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) {w dw : ℝ → M → ℝ}
    (hdw : ContinuousOn (Function.uncurry dw) (Icc s t ×ˢ univ))
    (hsp : ∀ q ∈ Icc s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (w q))
    (hjet : HasContinuousSpatialJets I 2 (Icc s t) w) :
    IntegrableOn (fun r => ∫ y, |heatTestResidual g w dw r y|
      ∂closedTransitionMeasure g K r t x) (Ioo s t) := by
  have hc := continuousOn_heatTestResidual_closed hg has htb hdw hsp hjet
  have h := hK.continuousOn_expectation_closed hg has hst htb x
    (w := fun r y => |heatTestResidual g w dw r y|) hc.abs
  exact h.integrableOn_Icc.mono_set Ioo_subset_Icc_self

variable [NeZero (Module.finrank ℝ E)]

/-- The terminal duality identity uses only C2 spatial regularity, a continuous
actual first time derivative, and the stated absolute space-time integrability.
The final value comes from the exact Dirac row, with no diagonal density assertion. -/
theorem IsEvolvingHeatKernel.expectation_terminal_C2
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) {w dw : ℝ → M → ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Icc s t ×ˢ univ))
    (hdw : ContinuousOn (Function.uncurry dw) (Ioo s t ×ˢ univ))
    (hw' : ∀ q ∈ Ioo s t, ∀ y, HasDerivAt (fun v => w v y) (dw q y) q)
    (hsp : ∀ q ∈ Ioo s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (w q))
    (hjet : HasContinuousSpatialJets I 2 (Ioo s t) w)
    (habs : IntegrableOn (fun r => ∫ y, |heatTestResidual g w dw r y|
      ∂closedTransitionMeasure g K r t x) (Ioo s t)) :
    (∀ r ∈ Ioo s t, Integrable (heatTestResidual g w dw r)
      (closedTransitionMeasure g K r t x)) ∧
    IntegrableOn (fun r => ∫ y, heatTestResidual g w dw r y
      ∂closedTransitionMeasure g K r t x) (Ioo s t) ∧
    w t x - (∫ y, w s y ∂closedTransitionMeasure g K s t x) =
      ∫ r in Ioo s t, ∫ y, heatTestResidual g w dw r y
        ∂closedTransitionMeasure g K r t x := by
  have hR := continuousOn_heatTestResidual_open hg has htb hdw hsp hjet
  have hspace (r : ℝ) (hr : r ∈ Ioo s t) :
      Integrable (heatTestResidual g w dw r) (closedTransitionMeasure g K r t x) := by
    let := hK.classicalCore.closedTransitionMeasure_isProbability
      (has.trans hr.1.le) hr.2.le htb x
    have hc : Continuous (heatTestResidual g w dw r) :=
      hR.comp_continuous (continuous_const.prodMk continuous_id)
        (fun y => ⟨hr, mem_univ y⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F := fun r => ∫ y, w r y ∂closedTransitionMeasure g K r t x
  let D := fun r => ∫ y, heatTestResidual g w dw r y ∂closedTransitionMeasure g K r t x
  have hDc : ContinuousOn D (Ioo s t) :=
    hK.continuousOn_expectation_open hg has htb x hR
  have hDi : IntegrableOn D (Ioo s t) := by
    apply habs.mono' (hDc.aestronglyMeasurable measurableSet_Ioo)
    exact ae_of_all _ (fun r => by
      simpa only [D, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (heatTestResidual g w dw r))
  have hFc : ContinuousOn F (Icc s t) :=
    hK.continuousOn_expectation_closed hg has hst.le htb x hw
  have hl := tendsto_nhdsWithin_mono_left Ioo_subset_Icc_self
    (hFc s ⟨le_rfl, hst.le⟩).tendsto
  have hr := tendsto_nhdsWithin_mono_left Ioo_subset_Icc_self
    (hFc t ⟨hst.le, le_rfl⟩).tendsto
  rw [nhdsWithin_Ioo_eq_nhdsGT hst] at hl
  rw [nhdsWithin_Ioo_eq_nhdsLT hst] at hr
  have hd (r : ℝ) (hr : r ∈ Ioo s t) : HasDerivAt F (D r) r :=
    hK.expectation_hasDerivAt_C2 hg
      (hw.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)) hdw hw' hsp has htb hr x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hst hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr hDi) hl hr
  rw [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo] at hFTC
  refine ⟨hspace, hDi, ?_⟩
  simpa only [F, D, closedTransitionMeasure_self, integral_dirac] using hFTC.symm

end RicciFlow.Analysis.Heat.Evolving

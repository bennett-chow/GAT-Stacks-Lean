/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionError
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Time-integrated propagation of the actual heat-test overlap -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual heat-test expectation loses at most the time-integrated
source budget. Endpoint scale inequalities imply the needed ratio bounds
throughout the interval. Time integrability is proved internally. -/
theorem integral_selfsimilarHeatTest_ge_sub_error
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s u v T₀ T₁ A B W m κ V : ℝ} (hflow : Ioo a T₀ ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hau : a < u) (hsu : s < u) (huv : u ≤ v)
    (hv₀ : v < T₀) (h₀b : T₀ ≤ b) (hv₁ : v < T₁) (h₁b : T₁ ≤ b)
    (hm : 0 < m) (hmσ : m ≤ u - s) (hshort : v - s ≤ T₀ - v)
    (hA : (T₀ - u) / (u - s) ≤ A)
    (hB : 0 ≤ B) (hW : W ≤ 0) (hκ : 0 ≤ κ) (p q : M)
    (hf : ∀ t ∈ Icc u v, ∀ x, -B ≤ kernelPotential S.base.metric K t T₀ p x)
    (hR : ∀ t ∈ Icc u v, ∀ x, -κ ≤ metricScalarAt (S.base.metric t) x)
    (hV : ∀ t ∈ Icc u v, ∀ x, K q T₁ x t ≤ V) :
    (∫ x, selfsimilarHeatTest S.base.metric K T₀ s p W u x
      ∂conjugateKernelMeasure S.base.metric K T₁ q u) -
      selfsimilarHeatTestConstant (Module.finrank ℝ E) A B * V *
        (∫ t in u..v, selfsimilarHeatErrorIntegral S.base.metric K T₀ p W m A κ t) ≤
      ∫ x, selfsimilarHeatTest S.base.metric K T₀ s p W v x
        ∂conjugateKernelMeasure S.base.metric K T₁ q v := by
  let P := fun t => ∫ x, selfsimilarHeatTest S.base.metric K T₀ s p W t x
    ∂conjugateKernelMeasure S.base.metric K T₁ q t
  let G := selfsimilarHeatErrorIntegral S.base.metric K T₀ p W m A κ
  let C := selfsimilarHeatTestConstant (Module.finrank ℝ E) A B
  have htime (t : ℝ) (ht : t ∈ Icc u v) : t ∈ Ioo a T₀ :=
    ⟨hau.trans_le ht.1, ht.2.trans_lt hv₀⟩
  have hst (t : ℝ) (ht : t ∈ Icc u v) : s < t := hsu.trans_le ht.1
  have hcarrier : Ioo a T₀ ⊆ J.carrier := hflow.trans J.regular_subset
  have hGc : ContinuousOn G (Icc u v) :=
    (selfsimilarHeatErrorIntegral_continuousOn S hS hK hg h₀b hcarrier p W m A κ).mono
      (fun t ht => htime t ht)
  have hGi : IntegrableOn G (Icc u v) := hGc.integrableOn_Icc
  have hPd (t : ℝ) (ht : t ∈ Icc u v) : DifferentiableAt ℝ P t :=
    (integral_selfsimilarHeatTest_hasDerivAt S hS hflow hg hK (htime t ht).1
      (hst t ht) (htime t ht).2 h₀b (ht.2.trans_lt hv₁) h₁b p q W).differentiableAt
  have hpoint (t : ℝ) (ht : t ∈ Icc u v) : -C * V * G t ≤ deriv P t := by
    have hmt : m ≤ t - s := hmσ.trans (sub_le_sub_right ht.1 s)
    have h₁ : 1 ≤ (T₀ - t) / (t - s) := (one_le_div (sub_pos.mpr (hst t ht))).mpr
      (by linarith only [hshort, ht.2])
    have hA0 : 0 ≤ A := (div_pos (sub_pos.mpr (huv.trans_lt hv₀)) (sub_pos.mpr hsu)).le.trans hA
    have hAt : (T₀ - t) / (t - s) ≤ A := by
      apply (div_le_iff₀ (sub_pos.mpr (hst t ht))).mpr
      have hb := (div_le_iff₀ (sub_pos.mpr hsu)).mp hA
      have hp := mul_nonneg hA0 (sub_nonneg.mpr ht.1)
      nlinarith only [hb, hp, ht.1]
    exact deriv_integral_selfsimilarHeatTest_ge S hS hflow hg hK (htime t ht).1
      (htime t ht).2 h₀b (ht.2.trans_lt hv₁) h₁b hm hmt h₁ hAt hB hW hκ p q
      (hf t ht) (hR t ht) (hV t ht)
  have hFTC : (∫ t in u..v, -C * V * G t) ≤ P v - P u :=
    intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le huv
      (fun t ht => (hPd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hPd t (Ioo_subset_Icc_self ht)).hasDerivAt.hasDerivWithinAt)
      (hGi.const_mul (-C * V)) (fun t ht => hpoint t (Ioo_subset_Icc_self ht))
  rw [intervalIntegral.integral_const_mul] at hFTC
  change P u - C * V * (∫ t in u..v, G t) ≤ P v
  linarith only [hFTC]

end RicciFlow.Bamler.Structure

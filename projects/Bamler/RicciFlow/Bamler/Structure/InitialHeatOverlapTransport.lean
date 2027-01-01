/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.InitialHeatOverlap
import RicciFlow.Bamler.Structure.KernelPowerComparisonScaled

/-! # Initial overlap from the actual Wasserstein bound

The earlier kernel power comparison, with its poles exchanged, supplies
the comparison used by Jensen. This does not use distance expansion.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A Wasserstein bound at a later comparison time yields a quantitative
lower heat-test overlap at the earlier time. Its constant uses only the
displayed time scales, dimension, entropy bound, and transport data.
The original first pole supplies the Nash lower bound. -/
theorem integral_selfsimilarHeatTest_ge_of_wassersteinOne_le
    {l : ℝ} (hl : 0 < l) (hl1 : l < 1) (R Y W : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) ^ 2 * L0 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s t r T₀ T₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hat : a ≤ t) (htr : t < r) (hr₀ : r ≤ T₀) (hr₁ : r ≤ T₁)
    (h₀b : T₀ ≤ b) (h₁b : T₁ ≤ b) (hst : s < t)
    (hα : 1 ≤ (T₀ - t) / (t - s)) (p q : M)
    (hR : ∀ x, R / (r - t) ≤ metricScalarAt (S.base.metric t) x)
    (hL0 : T₀ - r ≤ L0 * (r - t)) (hL1 : T₁ - r ≤ L1 * (r - t))
    (hW : (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hK (hat.trans htr.le) hr₀ h₀b p)
      (conjugateKernelProbability S.base.metric K hK (hat.trans htr.le) hr₁ h₁b q)).toReal ≤
        D * Real.sqrt (r - t))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K t T₀ p) :
    let n := Module.finrank ℝ E
    let d := (r - t) ^ ((n : ℝ) / 2)
    let C := kernelPowerComparisonConstant n l R Y D L1 L0 * d ^ l / d
    selfsimilarHeatOverlapLower n (t - s) (T₀ - t) W C l 0 ≤
      ∫ x, selfsimilarHeatTest S.base.metric K T₀ s p W t x
        ∂conjugateKernelMeasure S.base.metric K T₁ q t := by
  let n := Module.finrank ℝ E
  let d := (r - t) ^ ((n : ℝ) / 2)
  let C₀ := kernelPowerComparisonConstant n l R Y D L1 L0
  let C := C₀ * d ^ l / d
  have hd : 0 < d := Real.rpow_pos_of_pos (sub_pos.mpr htr) _
  have hC₀ : 0 < C₀ := kernelPowerComparisonConstant_pos _ _ _ _ _ _ _
  have hC : 0 < C := div_pos (mul_pos hC₀ (Real.rpow_pos_of_pos hd _)) hd
  have hW' : (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hK (hat.trans htr.le) hr₁ h₁b q)
      (conjugateKernelProbability S.base.metric K hK (hat.trans htr.le) hr₀ h₀b p)).toReal ≤
        D * Real.sqrt (r - t) := by
    rw [riemannianWassersteinOne_comm]
    exact hW
  have hnorm := normalized_kernel_power_comparison_bound hl hl1 R Y D L1 L0 hsmall
    S hS hK hg hflow hcarrier hat htr hr₁ hr₀ h₁b h₀b q p hR hL1 hL0 hW' hN
  have hpow (x : M) : K p T₀ x t ≤ C * (K q T₁ x t) ^ l := by
    have hh := hnorm x
    change d * K p T₀ x t ≤ C₀ * (d * K q T₁ x t) ^ l at hh
    rw [Real.mul_rpow hd.le (hK.positive t T₁ hat (htr.trans_le hr₁) h₁b q x).le] at hh
    apply (mul_le_mul_iff_of_pos_left hd).mp
    convert hh using 1
    dsimp only [C]
    field_simp
  have hbase := integral_selfsimilarHeatTest_ge_of_kernel_power_le (W := W) hK hat
    (htr.trans_le hr₀) h₀b (htr.trans_le hr₁) h₁b hst hC hl p q hpow
  have hN0 : pointedNashEntropy S.base.metric K t T₀ p ≤ 0 := by
    have hh := pointedNashEntropy_nonpos S hS hK hg h₀b
      (fun z hz => hflow ⟨hz.1, hz.2.trans_le h₀b⟩)
      (fun z hz => hcarrier ⟨hz.1, hz.2.trans h₀b⟩)
      (show T₀ - t ∈ Ioc 0 (T₀ - a) from
        ⟨sub_pos.mpr (htr.trans_le hr₀), sub_le_sub_left hat T₀⟩) p
    simpa only [sub_sub_cancel, SolutionOn.family_metric] using hh
  apply le_trans _ hbase
  unfold selfsimilarHeatOverlapLower
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    have hcoef : 0 ≤ (T₀ - t) / (t - s) + l⁻¹ - 1 := by
      linarith only [hα, (inv_pos.mpr hl).le]
    exact mul_le_mul_of_nonpos_left (add_le_add hN0 le_rfl) (neg_nonpos.mpr hcoef)
  · exact (div_pos (mul_pos (mul_pos (prefactor_pos n (sub_pos.mpr hst)) (Real.exp_pos _))
      (Real.exp_pos _)) (prefactor_pos n (sub_pos.mpr (htr.trans_le hr₀)))).le

end RicciFlow.Bamler.Structure

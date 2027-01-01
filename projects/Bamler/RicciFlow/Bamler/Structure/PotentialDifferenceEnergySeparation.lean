/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceCommonEnergySeparation
import RicciFlow.Bamler.Structure.SplittingMixedTimeTransport

/-! # Original mixed-time transport and potential-gradient separation

The literal source hypotheses feed the common-time primary through the
actual Wasserstein triangle and the proved threshold comparison.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Tensor0SBundle RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original pairwise Wasserstein separation forces the actual
base-band test-gradient energy to be at least rho, with no ordering of
the two pole times. All good times, centers, retained sets and comparison
constants are constructed from the original data. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_gradient_energy_ge
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U V δ Y D ρ D₀ : ℝ} {p q z : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p)
    (hU : IsAlmostSelfsimilar S K U δ 1 q) (hV : IsAlmostSelfsimilar S K V δ 1 z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b) (hVb : V ≤ b)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hTU : T ≤ U) (hTV : T ≤ V)
    (hDsep : potentialSeparationDistanceThreshold (Module.finrank ℝ E) Y ≤ D₀)
    (hsmall : δ ≤ potentialSeparationSelfsimilarThreshold (Module.finrank ℝ E) Y D ρ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hanchorV : -Y ≤ pointedNashEntropy S.base.metric K (V - 1) V z)
    (hgapU : U - T ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ρ)
    (hgapV : V - T ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ρ) :
    let hav : a ≤ T - 10 := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_left _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by
        simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ T - 1 := hav.trans (by linarith)
    let hwT : T - 1 ≤ T := by linarith
    let hvT : T - 10 ≤ T := by linarith
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw hwT hTb p)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans hTU) hUb q)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans hTV) hVb z)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    let havρ : a ≤ T - 2 * ρ := hav.trans (by linarith only [hρ.2])
    let hvρT : T - 2 * ρ ≤ T := by linarith only [hρ.1]
    D₀ * Real.sqrt ρ ≤ (riemannianWassersteinOne (S.base.metric (T - 2 * ρ))
      (conjugateKernelProbability S.base.metric K hK havρ (hvρT.trans hTU) hUb q)
      (conjugateKernelProbability S.base.metric K hK havρ (hvρT.trans hTV) hVb z)).toReal →
    ρ ≤ ∫ t in (T - 2)..(T - 1), ∫ x,
      normGradSqFun (S.base.metric t)
        (fun y => kernelPotentialDifference S.base.metric K T U 1 p q t y -
          kernelPotentialDifference S.base.metric K T V 1 p z t y) x
            ∂conjugateKernelMeasure S.base.metric K T p t := by
  dsimp only
  intro hD0 hDU hDV hsep
  let n := Module.finrank ℝ E
  have hcommon : δ ≤ potentialSeparationCommonThreshold n Y (2 * D) 1 ρ :=
    hsmall.trans (potentialSeparationSelfsimilarThreshold_le_common n Y D ρ)
  have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_left _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have hinv := inv_anti₀ h.epsilon_pos hδ10
  norm_num at hinv
  have hh : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
  have hav : a ≤ T - 10 * (1 : ℝ) ^ 2 := by norm_num; linarith only [hh, hinv]
  have hDU' := splitting_common_time_wasserstein_le_of_source_bounds hK hav hTU hTb hUb p q
    (by simpa only [one_pow, mul_one] using hD0)
    (by simpa only [one_pow, mul_one] using hDU)
  have hDV' := splitting_common_time_wasserstein_le_of_source_bounds hK hav hTV hTb hVb p z
    (by simpa only [one_pow, mul_one] using hD0)
    (by simpa only [one_pow, mul_one] using hDV)
  exact h.kernelPotentialDifference_gradient_energy_ge_of_common_transport
    hU hV hS hK hg hflow hcarrier ha hTb hUb hVb
    (by norm_num : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1) hρ hTU hTV hDsep hcommon
    hanchor hanchorU hanchorV hgapU hgapV
    (show T - 1 ∈ Icc (T - (1 : ℝ)⁻¹) T by norm_num)
    (by simpa only [one_pow, mul_one] using hDU')
    (by simpa only [one_pow, mul_one] using hDV') hsep

end RicciFlow.Bamler.Structure

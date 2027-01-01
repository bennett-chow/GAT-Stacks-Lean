/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStaticFluctuationTransfer
import RicciFlow.Bamler.Structure.PotentialSeparationCenterEntropy

/-! # Dimension-only separation of original potential-difference energies

Original common-time transport produces the good slice used in the entropy argument.
The pole order is fixed before selection, and the final energy keeps its original order.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
namespace IsAlmostSelfsimilar
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Ordered original poles let the actual H30 good time contradict the
new dimension-only slice bound, forcing the original base-band energy. -/
private theorem kernelPotentialDifference_gradient_energy_ge_of_ordered_dimensionOnly_poles
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U V δ Y D ρ D₀ : ℝ} {p q z : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p)
    (hU : IsAlmostSelfsimilar S K U δ 1 q) (hV : IsAlmostSelfsimilar S K V δ 1 z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b) (hVb : V ≤ b)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hTU : T ≤ U) (hTV : T ≤ V)
    (hVU : V ≤ U)
    (hDsep : potentialSeparationDimensionOnlyDistance (Module.finrank ℝ E) ≤ D₀)
    (hsmall : δ ≤
      almostStaticFluctuationSelfsimilarThreshold (Module.finrank ℝ E) Y D ρ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hanchorV : -Y ≤ pointedNashEntropy S.base.metric K (V - 1) V z)
    (hgapU : U - T ≤ almostStaticFluctuationPoleGap (Module.finrank ℝ E) * ρ)
    (hgapV : V - T ≤ almostStaticFluctuationPoleGap (Module.finrank ℝ E) * ρ) :
    let hav : a ≤ T - 10 := by
      have hδ10 := (almostStaticFluctuationSelfsimilarThreshold_spec
        (Module.finrank ℝ E) Y D hsmall).1
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by
        simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ T - 1 := hav.trans (by linarith)
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (by linarith) hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (by linarith only [hTU]) hUb q)).toReal
        ≤ 2 * D →
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (by linarith) hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (by linarith only [hTV]) hVb z)).toReal
        ≤ 2 * D →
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
  intro hDU hDV hsep
  by_contra henergy
  have henergy' := lt_of_not_ge henergy
  have hp := h.exists_clamped_fluctuation_good_time_of_common_transport
    hU hV hS hK hg hflow hcarrier ha hTb hUb hVb hρ hTU hTV hsmall
    hanchor hanchorU hanchorV hgapU hgapV hDU hDV henergy'
  obtain ⟨c, hc, hccont, hcint, hqbar, hclamp, hecont, hei, he2i, he1, he2,
    hexpi, hexp, hcomp, howncont, howni, htransfer, s, hs, has, hscar, hsreg,
    hagei, hagei2, hagej, hagej2, hgap, herr, hQ⟩ := hp
  have hδspec := almostStaticFluctuationSelfsimilarThreshold_spec
    (Module.finrank ℝ E) Y D hsmall
  have hδinv := inv_anti₀ h.epsilon_pos hδspec.1
  norm_num at hδinv
  have ha' : a ≤ T - δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one] using ha
  have havρ : a ≤ T - 2 * ρ := by linarith only [ha', hδinv, hρ.2]
  have hsδ : s ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
    constructor <;> linarith only [hs.1, hs.2, hδinv, hδspec.2.1, hρ.1, hρ.2]
  have hR (x : M) : -δ ≤ metricScalarAt (S.base.metric s) x := by
    simpa only [SolutionOn.family_metric, inv_one, one_pow, mul_one] using
      h.scalar_lower s hsδ x
  have hcap := almostStaticFluctuationPoleGap_spec (Module.finrank ℝ E)
  have hstrict := own_energy_gt_of_short_window_wasserstein_separation
    S hS hK hg hflow hcarrier havρ hUb hρ ⟨hcap.1.le, hcap.2.2.2⟩
    ⟨h.epsilon_pos, h.epsilon_lt_one.le⟩ hTV hVU hgapU ⟨hs.1.le, hs.2.le⟩
    hDsep q z hR hsep
  exact (not_lt_of_ge hQ) hstrict

/-- Original pairwise separation forces coefficient-one base-band energy.
The threshold depends only on dimension, entropy, transport and scale;
the distance coefficient depends only on dimension. Both pole orders are covered. -/
theorem kernelPotentialDifference_gradient_energy_ge_of_dimensionOnly_common_transport
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U V δ Y D ρ D₀ : ℝ} {p q z : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p)
    (hU : IsAlmostSelfsimilar S K U δ 1 q) (hV : IsAlmostSelfsimilar S K V δ 1 z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b) (hVb : V ≤ b)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hTU : T ≤ U) (hTV : T ≤ V)
    (hDsep : potentialSeparationDimensionOnlyDistance (Module.finrank ℝ E) ≤ D₀)
    (hsmall : δ ≤
      almostStaticFluctuationSelfsimilarThreshold (Module.finrank ℝ E) Y D ρ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hanchorV : -Y ≤ pointedNashEntropy S.base.metric K (V - 1) V z)
    (hgapU : U - T ≤ almostStaticFluctuationPoleGap (Module.finrank ℝ E) * ρ)
    (hgapV : V - T ≤ almostStaticFluctuationPoleGap (Module.finrank ℝ E) * ρ) :
    let hav : a ≤ T - 10 := by
      have hδ10 := (almostStaticFluctuationSelfsimilarThreshold_spec
        (Module.finrank ℝ E) Y D hsmall).1
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by
        simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ T - 1 := hav.trans (by linarith)
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (by linarith) hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (by linarith only [hTU]) hUb q)).toReal
        ≤ 2 * D →
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (by linarith) hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (by linarith only [hTV]) hVb z)).toReal
        ≤ 2 * D →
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
  intro hDU hDV hsep
  by_cases hVU : V ≤ U
  · exact h.kernelPotentialDifference_gradient_energy_ge_of_ordered_dimensionOnly_poles
      hU hV hS hK hg hflow hcarrier ha hTb hUb hVb hρ hTU hTV hVU hDsep hsmall
      hanchor hanchorU hanchorV hgapU hgapV hDU hDV hsep
  have hUV : U ≤ V := le_of_not_ge hVU
  have hsep' := hsep
  rw [riemannianWassersteinOne_comm] at hsep'
  have hb := h.kernelPotentialDifference_gradient_energy_ge_of_ordered_dimensionOnly_poles
    hV hU hS hK hg hflow hcarrier ha hTb hVb hUb hρ hTV hTU hUV hDsep hsmall
    hanchor hanchorV hanchorU hgapV hgapU hDV hDU hsep'
  have hδ10 := (almostStaticFluctuationSelfsimilarThreshold_spec
    (Module.finrank ℝ E) Y D hsmall).1
  have hinv := inv_anti₀ h.epsilon_pos hδ10
  norm_num at hinv
  have ha' : a ≤ T - δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one] using ha
  convert hb using 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (T - 2) (T - 1) := by
    simpa only [uIcc_of_le (by linarith : T - 2 ≤ T - 1)] using ht
  have hat : a ≤ t := by linarith only [ht'.1, ha', hinv]
  have htU : t < U := by linarith only [ht'.2, hTU]
  have htV : t < V := by linarith only [ht'.2, hTV]
  apply integral_congr_ae
  filter_upwards with x
  rw [normGradSq_kernelPotentialDifference_sub_eq hK hat htU htV hUb hVb T 1 p q z x,
    normGradSq_kernelPotentialDifference_sub_eq hK hat htV htU hVb hUb T 1 p z q x]
  have hi : MDifferentiableAt I 𝓘(ℝ)
      (fun y => (U - t) * kernelPotential S.base.metric K t U q y) x :=
    (contMDiff_const.mul (kernelPotential_contMDiff hK hat htU hUb q)).mdifferentiableAt
      (by simp)
  have hj : MDifferentiableAt I 𝓘(ℝ)
      (fun y => (V - t) * kernelPotential S.base.metric K t V z y) x :=
    (contMDiff_const.mul (kernelPotential_contMDiff hK hat htV hVb z)).mdifferentiableAt
      (by simp)
  rw [normGradSqFun_sub_eq (S.base.metric t) hi hj,
    normGradSqFun_sub_eq (S.base.metric t) hj hi, (S.base.metric t).symm x]
  ring

end IsAlmostSelfsimilar

end RicciFlow.Bamler.Structure

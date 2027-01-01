/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSeparationCommonParameters
import RicciFlow.Bamler.Structure.FourthScalarSeparationWindow
import RicciFlow.Bamler.Structure.PotentialDifferenceCommonGradientFluctuation
import RicciFlow.Analysis.Heat.Evolving.MomentApproximation
import RicciFlow.Analysis.Calculus.IntegralMeanValue

/-! # Selecting the separation time from common-time transport

This is the contradiction branch of Bamler III `Cl_nabzizj_geq_la2`.
The original geometric data and a small base-band gradient energy produce
a time where the two scalar errors and the gradient error are jointly small.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- If the original test-function difference has small base-band energy,
there is one time where the actual fourth scalar defects and scaled-potential
gradient error have small combined integral. The coefficient for transferring
restricted measures is fixed in advance. No good time, error integrability
or approximate constant is an input. -/
theorem IsAlmostSelfsimilar.exists_separation_time_of_small_energy_of_common_transport
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U V δ Y D β ρ w : ℝ} {p q z : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p)
    (hU : IsAlmostSelfsimilar S K U δ 1 q) (hV : IsAlmostSelfsimilar S K V δ 1 z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b) (hVb : V ≤ b)
    (hβ : β ∈ Icc (1 / 2 : ℝ) 1) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hTU : T ≤ U) (hTV : T ≤ V)
    (hsmall : δ ≤ potentialSeparationCommonThreshold (Module.finrank ℝ E) Y D β ρ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hanchorV : -Y ≤ pointedNashEntropy S.base.metric K (V - 1) V z)
    (hgapU : U - T ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ρ)
    (hgapV : V - T ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ρ)
    (hw : w ∈ Icc (T - β⁻¹) T) :
    let haw : a ≤ w := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_left _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by
        simpa only [splittingStart, one_pow, mul_one] using ha
      have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hβ.1
      norm_num at hi
      linarith only [hh, hinv, hw.1, hi]
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw.2 hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (hw.2.trans hTU) hUb q)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw.2 hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (hw.2.trans hTV) hVb z)).toReal ≤ D →
    let g := S.base.metric
    let ui := kernelPotentialDifference g K T U 1 p q
    let uj := kernelPotentialDifference g K T V 1 p z
    (∫ t in (T - 2)..(T - 1), ∫ x,
      normGradSqFun (g t) (fun y => ui t y - uj t y) x
        ∂conjugateKernelMeasure g K T p t) < ρ →
    let Z := 2 * ((Module.finrank ℝ E : ℝ) + 1 + Real.log 8)
    let C := Real.exp Z * splittingWeightedComparisonBound (Module.finrank ℝ E) Y (D / 2) ρ (-1) 0
    let Qi := fun t => ∫ x,
      |-(U - t) * (normGradSqFun (g t) (kernelPotential g K t U q) x +
        metricScalarAt (g t) x) + kernelPotential g K t U q x -
          pointedNashEntropy g K (U - 1) U q| ∂conjugateKernelMeasure g K U q t
    let Qj := fun t => ∫ x,
      |-(V - t) * (normGradSqFun (g t) (kernelPotential g K t V z) x +
        metricScalarAt (g t) x) + kernelPotential g K t V z x -
          pointedNashEntropy g K (V - 1) V z| ∂conjugateKernelMeasure g K V z t
    let G := fun c t => ∫ x,
      |normGradSqFun (g t) (fun y => (U - t) * kernelPotential g K t U q y -
        (V - t) * kernelPotential g K t V z y) x - c|
          ∂conjugateKernelMeasure g K T p t
    ∃ c : ℝ, c ≤ 2 * ρ ∧ ∃ t ∈ Icc (T - 3 * ρ / 2) (T - ρ),
      Qi t + C * Qj t + (C / ρ) * G c t ≤ 1 / 8 := by
  dsimp only
  intro hDU hDV henergy
  let n := Module.finrank ℝ E
  let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
  let C := Real.exp Z * splittingWeightedComparisonBound n Y (D / 2) ρ (-1) 0
  let ξ := ρ ^ 2 / (128 * (1 + C))
  let ε := min (ρ / 2) (ρ / (32 * (1 + C)))
  have hC : 0 < C := mul_pos (Real.exp_pos _)
    (splittingWeightedComparisonBound_pos _ _ _ _ _ _)
  obtain ⟨hξ, hε, hερ, hcomp, hinner, hscalar, hbudget, hfour⟩ :=
    potentialSeparationCommonThreshold_spec n Y D β hρ hsmall
  change 0 < ξ at hξ
  change ε ∈ Ioo (0 : ℝ) 1 at hε
  change ε ≤ ρ / 2 at hερ
  change δ ≤ potentialDifferenceCommonInnerThreshold n Y D β (ρ / 2) ξ at hinner
  change δ ≤ weightedScalarTraceSolitonThreshold n Y ε at hscalar
  change (1 + C) * ε + (4 * C / ρ) * ξ ≤ ρ / 16 at hbudget
  change 4 * ξ ≤ ρ at hfour
  have hβpos : 0 < β := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hβ.1
  have hβinv : 1 ≤ β⁻¹ := (one_le_inv₀ hβpos).mpr hβ.2
  have hθ : ρ / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith only [hρ.1], by linarith only [hρ.2]⟩
  have hcap : potentialSeparationPoleGap n ≤ 1 / 10 := min_le_left _ _
  have hUT : U - T ≤ ρ / 10 := by
    have hh := hgapU.trans (mul_le_mul_of_nonneg_right hcap hρ.1.le)
    linarith only [hh]
  have hVT : V - T ≤ ρ / 10 := by
    have hh := hgapV.trans (mul_le_mul_of_nonneg_right hcap hρ.1.le)
    linarith only [hh]
  have hsepU : |T - U| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hTU)]; linarith only [hUT, hρ.2]
  have hsepV : |T - V| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hTV)]; linarith only [hVT, hρ.2]
  obtain ⟨c, hGc, hGi⟩ :=
    h.kernelPotentialDifference_sub_gradient_almost_constant_of_common_transport
    hU hV hS hK hg hflow hcarrier ha hTb hUb hVb hβpos hθ hξ hTU hTV hinner
    hanchor hanchorU hanchorV (hsepU.trans hβinv) (hsepV.trans hβinv) hw hDU hDV
  let g := S.base.metric
  let G := fun t => ∫ x,
    |normGradSqFun (g t) (fun y => (U - t) * kernelPotential g K t U q y -
      (V - t) * kernelPotential g K t V z y) x - c|
        ∂conjugateKernelMeasure g K T p t
  change ContinuousOn G (Icc (T - (ρ / 2)⁻¹) (T - ρ / 2)) at hGc
  change (∫ t in (T - (ρ / 2)⁻¹)..(T - ρ / 2), G t) ≤ 4 * ξ at hGi
  have hhalf : ρ / 2 ≤ 1 / 2 := by linarith only [hρ.2]
  have hinv : (2 : ℝ) ≤ (ρ / 2)⁻¹ := by
    calc
      (2 : ℝ) = (1 / 2 : ℝ)⁻¹ := by norm_num
      _ ≤ (ρ / 2)⁻¹ := inv_anti₀ hθ.1 hhalf
  have hlong : T - (ρ / 2)⁻¹ ≤ T - ρ / 2 := by linarith only [hinv, hhalf]
  have hbase : T - 2 ≤ T - 1 := by linarith
  have hgood : T - 3 * ρ / 2 < T - ρ := by linarith only [hρ.1]
  have hgoodsub : Icc (T - 3 * ρ / 2) (T - ρ) ⊆
      Icc (T - (ρ / 2)⁻¹) (T - ρ / 2) := by
    intro t ht
    constructor <;> linarith only [ht.1, ht.2, hinv, hρ.1, hρ.2]
  have hG0 : ∀ t, 0 ≤ G t := fun t => integral_nonneg (fun x => abs_nonneg _)
  have hGlong : IntervalIntegrable G volume (T - (ρ / 2)⁻¹) (T - ρ / 2) :=
    hGc.intervalIntegrable_of_Icc (μ := volume) hlong
  have hGbase : (∫ t in (T - 2)..(T - 1), G t) ≤ 4 * ξ :=
    (intervalIntegral.integral_mono_interval (by linarith only [hinv]) hbase
      (by linarith only [hhalf]) (Filter.Eventually.of_forall hG0) hGlong).trans hGi
  have hGgood : (∫ t in (T - 3 * ρ / 2)..(T - ρ), G t) ≤ 4 * ξ :=
    (intervalIntegral.integral_mono_interval (by linarith only [hinv, hρ.2]) hgood.le
      (by linarith only [hρ.1]) (Filter.Eventually.of_forall hG0) hGlong).trans hGi
  have hδ10 : δ ≤ 1 / 10 := (hcomp.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδinv := inv_anti₀ h.epsilon_pos hδ10
  norm_num at hδinv
  have ha' : a ≤ T - δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one] using ha
  have habase : a ≤ T - 2 := by linarith only [ha', hδinv]
  let ui := kernelPotentialDifference g K T U 1 p q
  let uj := kernelPotentialDifference g K T V 1 p z
  have hui : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry ui)
      (Icc (T - 2) (T - 1) ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn hK hTb hUb 1 p q).mono
      (prod_mono (fun t ht => ⟨habase.trans ht.1,
        lt_min (by linarith only [ht.2]) (by linarith only [ht.2, hTU])⟩) Subset.rfl)
  have huj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry uj)
      (Icc (T - 2) (T - 1) ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn hK hTb hVb 1 p z).mono
      (prod_mono (fun t ht => ⟨habase.trans ht.1,
        lt_min (by linarith only [ht.2]) (by linarith only [ht.2, hTV])⟩) Subset.rfl)
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (show Icc (T - 2) (T - 1) ⊆ Icc a b from
      fun t ht => ⟨habase.trans ht.1, ht.2.trans (by linarith only [hTb])⟩) Subset.rfl)
  have hcenergy := gradient_norm_sq_continuousOn_family g hmetric
    (fun t x => ui t x - uj t x) (hui.sub huj)
  have happrox := abs_moving_integral_sub_const_mul_length_le hK hg habase hbase
    (by linarith : T - 1 < T) hTb p
    (fun t x => normGradSqFun (g t) (fun y => ui t y - uj t y) x) hcenergy c
  have he : (∫ t in (T - 2)..(T - 1), ∫ x,
      |normGradSqFun (g t) (fun y => ui t y - uj t y) x - c|
        ∂conjugateKernelMeasure g K T p t) = ∫ t in (T - 2)..(T - 1), G t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (T - 2) (T - 1) := by simpa only [uIcc_of_le hbase] using ht
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (fun v : ℝ => |v - c|)
      (normGradSq_kernelPotentialDifference_sub_eq hK (habase.trans ht'.1)
        (by linarith only [ht'.2, hTU]) (by linarith only [ht'.2, hTV])
        hUb hVb T 1 p q z x)
  rw [he, show (T - 1) - (T - 2) = 1 by ring, mul_one] at happrox
  have hc : c ≤ 2 * ρ := by
    have hh := (abs_le.mp happrox).1
    change (∫ t in (T - 2)..(T - 1), ∫ x,
      normGradSqFun (g t) (fun y => ui t y - uj t y) x
        ∂conjugateKernelMeasure g K T p t) < ρ at henergy
    linarith only [hh, henergy, hGbase, hfour]
  obtain ⟨hQic, hQi⟩ := hU.fourth_scalar_error_on_separation_window hS hK hg hflow hcarrier
    ha hUb hρ hε hερ hTU hUT hscalar hanchorU
  obtain ⟨hQjc, hQj⟩ := hV.fourth_scalar_error_on_separation_window hS hK hg hflow hcarrier
    ha hVb hρ hε hερ hTV hVT hscalar hanchorV
  let Qi := fun t => ∫ x,
    |-(U - t) * (normGradSqFun (g t) (kernelPotential g K t U q) x +
      metricScalarAt (g t) x) + kernelPotential g K t U q x -
        pointedNashEntropy g K (U - 1) U q| ∂conjugateKernelMeasure g K U q t
  let Qj := fun t => ∫ x,
    |-(V - t) * (normGradSqFun (g t) (kernelPotential g K t V z) x +
      metricScalarAt (g t) x) + kernelPotential g K t V z x -
        pointedNashEntropy g K (V - 1) V z| ∂conjugateKernelMeasure g K V z t
  change ContinuousOn Qi (Icc (T - 3 * ρ / 2) (T - ρ)) at hQic
  change ContinuousOn Qj (Icc (T - 3 * ρ / 2) (T - ρ)) at hQjc
  change (∫ t in (T - 3 * ρ / 2)..(T - ρ), Qi t) ≤ ε at hQi
  change (∫ t in (T - 3 * ρ / 2)..(T - ρ), Qj t) ≤ ε at hQj
  let F := fun t => Qi t + C * Qj t + (C / ρ) * G t
  have hFc : ContinuousOn F (Icc (T - 3 * ρ / 2) (T - ρ)) :=
    (hQic.add (hQjc.const_mul C)).add ((hGc.mono hgoodsub).const_mul (C / ρ))
  have hii : IntervalIntegrable Qi volume (T - 3 * ρ / 2) (T - ρ) :=
    hQic.intervalIntegrable_of_Icc (μ := volume) hgood.le
  have hji : IntervalIntegrable Qj volume (T - 3 * ρ / 2) (T - ρ) :=
    hQjc.intervalIntegrable_of_Icc (μ := volume) hgood.le
  have hgi : IntervalIntegrable G volume (T - 3 * ρ / 2) (T - ρ) :=
    (hGc.mono hgoodsub).intervalIntegrable_of_Icc (μ := volume) hgood.le
  have hFi : (∫ t in (T - 3 * ρ / 2)..(T - ρ), F t) ≤ ρ / 16 := by
    change (∫ t in (T - 3 * ρ / 2)..(T - ρ), Qi t + C * Qj t + (C / ρ) * G t) ≤ _
    rw [intervalIntegral.integral_add (hii.add (hji.const_mul C)) (hgi.const_mul (C / ρ)),
      intervalIntegral.integral_add hii (hji.const_mul C),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hb := add_le_add (add_le_add hQi (mul_le_mul_of_nonneg_left hQj hC.le))
      (mul_le_mul_of_nonneg_left hGgood (div_nonneg hC.le hρ.1.le))
    apply hb.trans
    convert hbudget using 1
    ring
  have havg : (∫ t in (T - 3 * ρ / 2)..(T - ρ), F t) ≤
      ((T - ρ) - (T - 3 * ρ / 2)) * (1 / 8) := by
    convert hFi using 1
    ring
  obtain ⟨t, ht, hFt⟩ := RicciFlow.Analysis.Calculus.exists_time_le_of_integral_le_mul
    hgood hFc havg
  exact ⟨c, hc, t, ht, hFt⟩

end RicciFlow.Bamler.Structure

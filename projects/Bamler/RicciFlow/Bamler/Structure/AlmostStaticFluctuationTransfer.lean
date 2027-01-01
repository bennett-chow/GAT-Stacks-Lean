/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStaticFluctuationParameters
import RicciFlow.Bamler.Structure.PotentialDifferenceCommonGradientFluctuation
import RicciFlow.Bamler.Structure.SplittingCommonWeightedComparison
import RicciFlow.Bamler.Structure.SelfsimilarExponentialMass
import RicciFlow.Analysis.Heat.Evolving.MomentApproximation
import RicciFlow.Analysis.Heat.Evolving.KernelDoubleCauchy
import RicciFlow.Geometry.Operator.Gradient.AddBounds
import Mathlib.MeasureTheory.Integral.Average

/-! # Clamped fluctuations and actual own-measure good times

The original three selfsimilar poles and common-time transport produce all
moments and comparison data. Constants are fixed before geometry or time selection.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original geometric data produce the clamped moving-kernel fluctuation packet
and a strict-interior good time for the designated own pole. -/
theorem IsAlmostSelfsimilar.exists_clamped_fluctuation_good_time_of_common_transport
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U V δ Y D ρ : ℝ} {p q z : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p)
    (hU : IsAlmostSelfsimilar S K U δ 1 q) (hV : IsAlmostSelfsimilar S K V δ 1 z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b) (hVb : V ≤ b)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hTU : T ≤ U) (hTV : T ≤ V)
    (hsmall : δ ≤ almostStaticFluctuationSelfsimilarThreshold (Module.finrank ℝ E) Y D ρ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hanchorV : -Y ≤ pointedNashEntropy S.base.metric K (V - 1) V z)
    (hgapU : U - T ≤ almostStaticFluctuationPoleGap (Module.finrank ℝ E) * ρ)
    (hgapV : V - T ≤ almostStaticFluctuationPoleGap (Module.finrank ℝ E) * ρ) :
    let haw : a ≤ T - 1 := by
      have hδ10 := (almostStaticFluctuationSelfsimilarThreshold_spec
        (Module.finrank ℝ E) Y D hsmall).1
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by
        simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (by linarith) hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (by linarith only [hTU]) hUb q)).toReal
        ≤ 2 * D →
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (by linarith) hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (by linarith only [hTV]) hVb z)).toReal
        ≤ 2 * D →
    let g := S.base.metric
    let ui := kernelPotentialDifference g K T U 1 p q
    let uj := kernelPotentialDifference g K T V 1 p z
    (∫ t in (T - 2)..(T - 1), ∫ x,
      normGradSqFun (g t) (fun y => ui t y - uj t y) x
        ∂conjugateKernelMeasure g K T p t) < ρ →
    let n := Module.finrank ℝ E
    let η := almostStaticFluctuationErrorBudget n Y D ρ
    let B := almostStaticFluctuationSecondMomentBound n Y D ρ
    let C := almostStaticFluctuationComparisonBound n Y D ρ
    let Q := fun t x => normGradSqFun (g t)
      (fun y => (U - t) * kernelPotential g K t U q y -
        (V - t) * kernelPotential g K t V z y) x
    let ν0 := fun t => conjugateKernelMeasure g K T p t
    let νi := fun t => conjugateKernelMeasure g K U q t
    ∃ c : ℝ, c ≤ ρ + η ∧
      ContinuousOn (fun t => ∫ x, |Q t x - c| ∂ν0 t)
        (Icc (T - (ρ / 2)⁻¹) (T - ρ / 2)) ∧
      (∫ t in (T - (ρ / 2)⁻¹)..(T - ρ / 2), ∫ x, |Q t x - c| ∂ν0 t) ≤ η ∧
      let qbar := max c 0
      let e := fun t x => |Q t x - qbar|
      qbar ∈ Icc (0 : ℝ) (2 * ρ) ∧
      (∀ t x, e t x ≤ |Q t x - c|) ∧
      ContinuousOn (Function.uncurry e) (Icc (T - 3 * ρ / 2) (T - ρ) ×ˢ univ) ∧
      IntegrableOn (fun t => ∫ x, e t x ∂ν0 t) (Icc (T - 3 * ρ / 2) (T - ρ)) ∧
      IntegrableOn (fun t => ∫ x, e t x ^ 2 ∂ν0 t) (Icc (T - 3 * ρ / 2) (T - ρ)) ∧
      (∫ t in (T - 3 * ρ / 2)..(T - ρ), ∫ x, e t x ∂ν0 t) ≤ η ∧
      (∫ t in (T - 3 * ρ / 2)..(T - ρ), ∫ x, e t x ^ 2 ∂ν0 t) ≤ B ∧
      IntegrableOn (fun t => ∫ x, Real.exp ((1 / 2) * kernelPotential g K t T p x) ∂ν0 t)
        (Icc (T - 3 * ρ / 2) (T - ρ)) ∧
      (∫ t in (T - 3 * ρ / 2)..(T - ρ),
        ∫ x, Real.exp ((1 / 2) * kernelPotential g K t T p x) ∂ν0 t) ≤
          Real.exp ((n : ℝ) + 1) ∧
      (∀ t ∈ Icc (T - 3 * ρ / 2) (T - ρ), νi t ≤
        ENNReal.ofReal C • (ν0 t).withDensity
          (fun x => ENNReal.ofReal (Real.exp ((1 / 8) * kernelPotential g K t T p x)))) ∧
      ContinuousOn (fun t => ∫ x, e t x ∂νi t) (Icc (T - 3 * ρ / 2) (T - ρ)) ∧
      IntegrableOn (fun t => ∫ x, e t x ∂νi t) (Icc (T - 3 * ρ / 2) (T - ρ)) ∧
      (∫ t in (T - 3 * ρ / 2)..(T - ρ), ∫ x, e t x ∂νi t) ≤ ρ ^ 2 / 8 ∧
      ∃ s ∈ Ioo (T - 3 * ρ / 2) (T - ρ),
        a < s ∧ s ∈ J.carrier ∧ s ∈ J.regular ∧
        ρ ≤ U - s ∧ U - s ≤ 2 * ρ ∧ ρ ≤ V - s ∧ V - s ≤ 2 * ρ ∧
        |U - V| ≤ almostStaticFluctuationPoleGap n * ρ ∧
        (∫ x, e s x ∂νi s) ≤ ρ ∧ (∫ x, Q s x ∂νi s) ≤ 3 * ρ := by
  dsimp only
  intro hDU hDV henergy
  let n := Module.finrank ℝ E
  let g := S.base.metric
  let η := almostStaticFluctuationErrorBudget n Y D ρ
  let B := almostStaticFluctuationSecondMomentBound n Y D ρ
  let C := almostStaticFluctuationComparisonBound n Y D ρ
  let ui := kernelPotentialDifference g K T U 1 p q
  let uj := kernelPotentialDifference g K T V 1 p z
  let Q := fun t x => normGradSqFun (g t)
    (fun y => (U - t) * kernelPotential g K t U q y -
      (V - t) * kernelPotential g K t V z y) x
  let ν0 := fun t => conjugateKernelMeasure g K T p t
  let νi := fun t => conjugateKernelMeasure g K U q t
  let s0 := T - 3 * ρ / 2
  let d0 := T - ρ
  obtain ⟨hδ10, hδρ, hδmoment, hδcomp, hδfluct⟩ :=
    almostStaticFluctuationSelfsimilarThreshold_spec n Y D hsmall
  obtain ⟨hηpos, hηρ, hηbudget⟩ := almostStaticFluctuationErrorBudget_spec n Y D hρ.1
  obtain ⟨hB1, hBsup, hC1, hCsup⟩ := almostStaticFluctuationBounds_spec n Y D ρ
  have hcap := almostStaticFluctuationPoleGap_spec n
  have hUT : U - T ≤ ρ / 10 := by
    have hh := hgapU.trans (mul_le_mul_of_nonneg_right hcap.2.2.2 hρ.1.le)
    linarith only [hh]
  have hVT : V - T ≤ ρ / 10 := by
    have hh := hgapV.trans (mul_le_mul_of_nonneg_right hcap.2.2.2 hρ.1.le)
    linarith only [hh]
  have hsepU : |T - U| ≤ (1 / 2 : ℝ)⁻¹ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hTU)]
    norm_num
    linarith only [hUT, hρ.2]
  have hsepV : |T - V| ≤ (1 / 2 : ℝ)⁻¹ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hTV)]
    norm_num
    linarith only [hVT, hρ.2]
  have hθ : ρ / 2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨by linarith only [hρ.1], by linarith only [hρ.2]⟩
  have hw : T - 1 ∈ Icc (T - (1 / 2 : ℝ)⁻¹) T := by
    norm_num
    linarith
  obtain ⟨c, hGc, hGi⟩ :=
    h.kernelPotentialDifference_sub_gradient_almost_constant_of_common_transport
      hU hV hS hK hg hflow hcarrier ha hTb hUb hVb (by norm_num) hθ
      (by exact div_pos hηpos (by norm_num)) hTU hTV hδfluct
      hanchor hanchorU hanchorV hsepU hsepV hw hDU hDV
  let G := fun t => ∫ x, |Q t x - c| ∂ν0 t
  change ContinuousOn G (Icc (T - (ρ / 2)⁻¹) (T - ρ / 2)) at hGc
  change (∫ t in (T - (ρ / 2)⁻¹)..(T - ρ / 2), G t) ≤ 4 * (η / 4) at hGi
  rw [show 4 * (η / 4) = η by ring] at hGi
  have hinvρ : (2 : ℝ) ≤ (ρ / 2)⁻¹ := by
    calc
      (2 : ℝ) = (1 / 2 : ℝ)⁻¹ := by norm_num
      _ ≤ (ρ / 2)⁻¹ := inv_anti₀ hθ.1 (by linarith only [hρ.2])
  have hlong : T - (ρ / 2)⁻¹ ≤ T - ρ / 2 := by
    linarith only [hinvρ, hρ.2]
  have hbase : T - 2 ≤ T - 1 := by linarith
  have hsd : s0 < d0 := by dsimp only [s0, d0]; linarith only [hρ.1]
  have hG0 : ∀ t, 0 ≤ G t := fun t => integral_nonneg (fun x => abs_nonneg _)
  have hGlong := hGc.intervalIntegrable_of_Icc (μ := volume) hlong
  have hGbase : (∫ t in (T - 2)..(T - 1), G t) ≤ η :=
    (intervalIntegral.integral_mono_interval (by linarith only [hinvρ]) hbase
      (by linarith only [hρ.2]) (Eventually.of_forall hG0) hGlong).trans hGi
  have hGshort : (∫ t in s0..d0, G t) ≤ η :=
    (intervalIntegral.integral_mono_interval
      (by dsimp only [s0]; linarith only [hinvρ, hρ.2]) hsd.le
      (by dsimp only [d0]; linarith only [hρ.1])
      (Eventually.of_forall hG0) hGlong).trans hGi
  have hδinv := inv_anti₀ h.epsilon_pos hδ10
  norm_num at hδinv
  have ha' : a ≤ T - δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one] using ha
  have ha10 : a ≤ T - 10 := by linarith only [ha', hδinv]
  have habase : a ≤ T - 2 := by linarith only [ha10]
  have has : a ≤ s0 := by dsimp only [s0]; linarith only [ha10, hρ.2]
  have hdT : d0 < T := by dsimp only [d0]; linarith only [hρ.1]
  have hreg (l r : ℝ) (hal : a ≤ l) (hrT : r < T) :
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry ui) (Icc l r ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry uj) (Icc l r ×ˢ univ) := by
    constructor
    · exact (kernelPotentialDifference_contMDiffOn hK hTb hUb 1 p q).mono
        (prod_mono (fun t ht => ⟨hal.trans ht.1,
          lt_min (ht.2.trans_lt hrT) ((ht.2.trans_lt hrT).trans_le hTU)⟩) Subset.rfl)
    · exact (kernelPotentialDifference_contMDiffOn hK hTb hVb 1 p z).mono
        (prod_mono (fun t ht => ⟨hal.trans ht.1,
          lt_min (ht.2.trans_lt hrT) ((ht.2.trans_lt hrT).trans_le hTV)⟩) Subset.rfl)
  have hQeq (t : ℝ) (hat : a ≤ t) (htT : t < T) (x : M) :
      normGradSqFun (g t) (fun y => ui t y - uj t y) x = Q t x :=
    normGradSq_kernelPotentialDifference_sub_eq hK hat (htT.trans_le hTU)
      (htT.trans_le hTV) hUb hVb T 1 p q z x
  have hQjoint (l r : ℝ) (hal : a ≤ l) (hrT : r < T) :
      ContinuousOn (Function.uncurry Q) (Icc l r ×ˢ univ) := by
    have hm := hg.contMDiffOn.mono (prod_mono
      (show Icc l r ⊆ Icc a b from fun t ht =>
        ⟨hal.trans ht.1, ht.2.trans (hrT.le.trans hTb)⟩) Subset.rfl)
    have hu := hreg l r hal hrT
    have hh := gradient_norm_sq_continuousOn_family g hm
      (fun t x => ui t x - uj t x) (hu.1.sub hu.2)
    apply hh.congr
    intro tx htx
    exact (hQeq tx.1 (hal.trans htx.1.1) (htx.1.2.trans_lt hrT) tx.2).symm
  have hcbase := hQjoint (T - 2) (T - 1) habase (by linarith)
  have happrox := abs_moving_integral_sub_const_mul_length_le hK hg habase hbase
    (by linarith : T - 1 < T) hTb p Q hcbase c
  have heqbase : (∫ t in (T - 2)..(T - 1), ∫ x,
      normGradSqFun (g t) (fun y => ui t y - uj t y) x ∂ν0 t) =
      ∫ t in (T - 2)..(T - 1), ∫ x, Q t x ∂ν0 t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (T - 2) (T - 1) := by
      simpa only [uIcc_of_le hbase] using ht
    exact integral_congr_ae (Eventually.of_forall fun x =>
      hQeq t (habase.trans ht'.1) (by linarith only [ht'.2]) x)
  change (∫ t in (T - 2)..(T - 1), ∫ x,
    normGradSqFun (g t) (fun y => ui t y - uj t y) x ∂ν0 t) < ρ at henergy
  rw [heqbase] at henergy
  rw [show (T - 1) - (T - 2) = 1 by ring, mul_one] at happrox
  have hc : c ≤ ρ + η := by
    have hh := (abs_le.mp happrox).1
    linarith only [hh, henergy, hGbase]
  let qbar := max c 0
  let e := fun t x => |Q t x - qbar|
  have hq0 : 0 ≤ qbar := le_max_right _ _
  have hqcap : qbar ≤ 2 * ρ := max_le
    (by linarith only [hc, hηρ]) (by linarith only [hρ.1])
  have hQ0 (t : ℝ) (x : M) : 0 ≤ Q t x := normGradSqFun_nonneg _ _ _
  have heclamp (t : ℝ) (x : M) : e t x ≤ |Q t x - c| := by
    by_cases hc0 : 0 ≤ c
    · simp only [e, qbar, max_eq_left hc0, le_refl]
    · have hc0' : c ≤ 0 := le_of_not_ge hc0
      have hQc : 0 ≤ Q t x - c := sub_nonneg.mpr (hc0'.trans (hQ0 t x))
      simp only [e, qbar, max_eq_right hc0', sub_zero,
        abs_of_nonneg (hQ0 t x), abs_of_nonneg hQc]
      linarith only [hc0']
  have hQc := hQjoint s0 d0 has hdT
  have hec : ContinuousOn (Function.uncurry e) (Icc s0 d0 ×ˢ univ) :=
    (hQc.sub continuousOn_const).abs
  have hGcshort : ContinuousOn (Function.uncurry (fun t x => |Q t x - c|))
      (Icc s0 d0 ×ˢ univ) := (hQc.sub continuousOn_const).abs
  have htime : Icc s0 d0 ⊆ Icc a T :=
    fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hprofile (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc s0 d0 ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, F t x ∂ν0 t) (Icc s0 d0) :=
    hK.continuousOn_conjugate_moving_integral hg
      (has.trans_lt (hsd.le.trans_lt hdT)) hTb p htime F hF
  have he2c : ContinuousOn (Function.uncurry (fun t x => e t x ^ 2))
      (Icc s0 d0 ×ˢ univ) := by
    intro tx htx
    exact (hec tx htx).pow 2
  have hE1c := hprofile e hec
  have hE2c := hprofile (fun t x => e t x ^ 2) he2c
  have hE1 : (∫ t in s0..d0, ∫ x, e t x ∂ν0 t) ≤ η := by
    have hh := moving_integral_le_const_mul_add hK hg has hsd.le hdT hTb p
      e (fun t x => |Q t x - c|) (fun _ _ => 0) hec hGcshort continuousOn_const
      1 (fun t _ x => by simpa only [add_zero, one_mul] using heclamp t x)
    simp only [integral_zero, intervalIntegral.integral_zero, add_zero, one_mul] at hh
    exact hh.trans hGshort
  have hlength : ρ ≤ 3 * ρ / 2 := by linarith only [hρ.1]
  obtain ⟨hRi, hRib⟩ := h.kernelPotentialDifference_gradient_four_on_long_band hU
    hS hK hg hflow hcarrier ha hTb hUb (by norm_num) hρ.1 hlength hTU hδmoment
    hanchor hanchorU hsepU hw hDU
  obtain ⟨hRj, hRjb⟩ := h.kernelPotentialDifference_gradient_four_on_long_band hV
    hS hK hg hflow hcarrier ha hTb hVb (by norm_num) hρ.1 hlength hTV hδmoment
    hanchor hanchorV hsepV hw hDV
  let R := potentialDifferenceGradientFourthBound n Y (2 * D) (1 / 2) ρ (3 * ρ / 2)
  let Ri := fun t x => normGradSqFun (g t) (ui t) x ^ 2
  let Rj := fun t x => normGradSqFun (g t) (uj t) x ^ 2
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (show Icc s0 d0 ⊆ Icc a b from fun t ht =>
      ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩) Subset.rfl)
  have hur := hreg s0 d0 has hdT
  have hRic : ContinuousOn (Function.uncurry Ri) (Icc s0 d0 ×ˢ univ) := by
    intro tx htx
    exact (gradient_norm_sq_continuousOn_family g hmetric ui hur.1 tx htx).pow 2
  have hRjc : ContinuousOn (Function.uncurry Rj) (Icc s0 d0 ×ˢ univ) := by
    intro tx htx
    exact (gradient_norm_sq_continuousOn_family g hmetric uj hur.2 tx htx).pow 2
  have hQ2c : ContinuousOn (Function.uncurry (fun t x => Q t x ^ 2))
      (Icc s0 d0 ×ˢ univ) := by
    intro tx htx
    exact (hQc tx htx).pow 2
  have hQ2 : (∫ t in s0..d0, ∫ x, Q t x ^ 2 ∂ν0 t) ≤ 16 * R := by
    have hh := moving_integral_le_const_mul_add hK hg has hsd.le hdT hTb p
      (fun t x => Q t x ^ 2) Ri Rj hQ2c hRic hRjc 8 (by
        intro t ht x
        rw [← hQeq t (has.trans ht.1) (ht.2.trans_lt hdT) x]
        have hui : ContMDiff I 𝓘(ℝ) ∞ (ui t) := by
          rw [← contMDiffOn_univ]
          exact hur.1.comp (contMDiffOn_const.prodMk contMDiffOn_id)
            (fun _ _ => ⟨ht, mem_univ _⟩)
        have huj : ContMDiff I 𝓘(ℝ) ∞ (uj t) := by
          rw [← contMDiffOn_univ]
          exact hur.2.comp (contMDiffOn_const.prodMk contMDiffOn_id)
            (fun _ _ => ⟨ht, mem_univ _⟩)
        exact normGradSqFun_sub_sq_le (g t) (hui.mdifferentiableAt (by simp))
          (huj.mdifferentiableAt (by simp)))
    have hb := mul_le_mul_of_nonneg_left (add_le_add hRib hRjb)
      (by norm_num : (0 : ℝ) ≤ 8)
    exact hh.trans (hb.trans_eq (by dsimp only [R, n]; ring))
  have hconst : (∫ t in s0..d0, ∫ _x : M, qbar ^ 2 ∂ν0 t) = qbar ^ 2 * (ρ / 2) := by
    calc
      _ = ∫ _t in s0..d0, qbar ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc s0 d0 := by simpa only [uIcc_of_le hsd.le] using ht
        let : IsProbabilityMeasure (ν0 t) :=
          hK.isProbabilityMeasure_conjugate (has.trans ht'.1) (ht'.2.trans hdT.le) hTb p
        simp only [integral_const, probReal_univ, one_smul]
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [s0, d0]
        ring
  have hE2 : (∫ t in s0..d0, ∫ x, e t x ^ 2 ∂ν0 t) ≤ B := by
    have hh := moving_integral_le_const_mul_add hK hg has hsd.le hdT hTb p
      (fun t x => e t x ^ 2) (fun t x => Q t x ^ 2) (fun _ _ => qbar ^ 2)
      he2c hQ2c continuousOn_const 2 (by
        intro t _ x
        dsimp only [e]
        rw [sq_abs]
        nlinarith only [sq_nonneg (Q t x + qbar)])
    rw [hconst] at hh
    have hqsq := pow_le_pow_left₀ hq0 hqcap 2
    have hqmul := mul_le_mul_of_nonneg_right hqsq
      (div_nonneg hρ.1.le (by norm_num : (0 : ℝ) ≤ 2))
    have hb : (∫ t in s0..d0, ∫ x, e t x ^ 2 ∂ν0 t) ≤ 32 * R + 4 * ρ ^ 3 := by
      nlinarith only [hh, hQ2, hqmul]
    exact hb.trans hBsup
  let W := fun t x => Real.exp ((1 / 8) * kernelPotential g K t T p x)
  let X := fun t x => Real.exp ((1 / 2) * kernelPotential g K t T p x)
  have hfc : ContinuousOn (Function.uncurry (fun t x => kernelPotential g K t T p x))
      (Icc s0 d0 ×ˢ univ) :=
    (kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
      (prod_mono (fun t ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩) Subset.rfl)
  have hWc : ContinuousOn (Function.uncurry W) (Icc s0 d0 ×ˢ univ) :=
    (hfc.const_mul (1 / 8)).rexp
  have hXc : ContinuousOn (Function.uncurry X) (Icc s0 d0 ×ˢ univ) :=
    (hfc.const_mul (1 / 2)).rexp
  have hXprofile := hprofile X hXc
  have hXslice (t : ℝ) (ht : t ∈ Icc s0 d0) :
      (∫ x, X t x ∂ν0 t) ≤ Real.exp ((n : ℝ) + 1) := by
    have htband : t ∈ Icc (splittingStart T (ρ / 2) 1)
        (splittingEnd T (ρ / 2) 1) := by
      simp only [splittingStart, splittingEnd, one_pow, mul_one]
      dsimp only [s0, d0] at ht
      constructor <;> linarith only [ht.1, ht.2, hinvρ, hρ.1, hρ.2]
    have hh := h.integral_exp_potential_le hS hK hg ha hTb
      (fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩) hδρ
      (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) htband
    simpa only [SolutionOn.family_metric] using hh
  have hXbound : (∫ t in s0..d0, ∫ x, X t x ∂ν0 t) ≤ Real.exp ((n : ℝ) + 1) := by
    have hh := intervalIntegral.integral_mono_on hsd.le
      (hXprofile.intervalIntegrable_of_Icc (μ := volume) hsd.le)
      intervalIntegrable_const hXslice
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    have hlen : d0 - s0 ≤ 1 := by dsimp only [s0, d0]; linarith only [hρ.2]
    exact hh.trans (mul_le_of_le_one_left (Real.exp_nonneg _) hlen)
  have hD0 : 0 ≤ 2 * D := (ENNReal.toReal_nonneg).trans hDU
  have hcompgap : U - T ≤ splittingWeightedComparisonGap n 0 (1 / 8) * ρ :=
    hgapU.trans (mul_le_mul_of_nonneg_right hcap.2.2.1 hρ.1.le)
  have hcomp0 : T - T ≤ splittingWeightedComparisonGap n 0 (1 / 8) * ρ := by
    rw [sub_self]
    exact mul_nonneg (splittingWeightedComparisonGap_spec n 0 (1 / 8)).1.le hρ.1.le
  have hcompcap : δ ≤ splittingWeightedComparisonThreshold n Y ((2 * D) / 2)
      ρ (3 * ρ / 2) 0 (1 / 8) := by
    simpa only [show (2 * D) / 2 = D by ring] using hδcomp
  have hcompare := h.weighted_kernel_comparison_of_common_transport
    (V := T) (z := p) hU hS hK hg
    hflow hcarrier ha hTb hUb hTb hρ (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1) hTU le_rfl hcompgap hcomp0 hcompcap
    hanchor hanchorU (show T - 1 ∈ Icc (T - 2) T by constructor <;> linarith)
    hDU (by simpa only [riemannianWassersteinOne, ProbabilityMeasure.wassersteinOne_self,
      ENNReal.toReal_zero] using hD0)
  have hmeasure (t : ℝ) (ht : t ∈ Icc s0 d0) :
      νi t ≤ ENNReal.ofReal C • (ν0 t).withDensity (fun x => ENNReal.ofReal (W t x)) := by
    have hh := hcompare t ht
    simp only [show (2 * D) / 2 = D by ring, zero_mul, Real.exp_zero,
      ENNReal.ofReal_one, withDensity_const, one_smul] at hh
    apply hh.trans
    exact IsOrderedSMul.smul_le_smul_right _ _ (ENNReal.ofReal_le_ofReal hCsup) _
  have htransfer := moving_integral_le_double_cauchy_of_measure_le hK hg has hsd.le
    hdT (hdT.trans_le hTU) hTb hUb p q e W hec hWc
    (fun _ _ _ => abs_nonneg _) (fun _ _ _ => (Real.exp_pos _).le)
    (show 0 ≤ C from le_trans zero_le_one hC1) hmeasure
  have hWfour : (fun t x => W t x ^ 4) = X := by
    funext t x
    dsimp only [W, X]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hown : (∫ t in s0..d0, ∫ x, e t x ∂νi t) ≤ ρ ^ 2 / 8 := by
    have hh := htransfer.2.2.2.2.2.2
    simp only [show ∀ t x, W t x ^ 4 = X t x from fun t x =>
      congrFun (congrFun hWfour t) x] at hh
    exact hh.trans (almostStaticFluctuationTransferBudget_spec n Y D hρ.1 hE1 hE2 hXbound)
  have hownc : ContinuousOn (fun t => ∫ x, e t x ∂νi t) (Icc s0 d0) := htransfer.1
  have howni : IntegrableOn (fun t => ∫ x, e t x ∂νi t) (Icc s0 d0) :=
    hownc.integrableOn_Icc
  have hvol0 : volume (Ioo s0 d0) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsd))
  have hvoltop : volume (Ioo s0 d0) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  obtain ⟨s, hs, haverage⟩ := exists_le_setAverage hvol0 hvoltop
    (howni.mono_set Ioo_subset_Icc_self)
  have herror : (∫ x, e s x ∂νi s) ≤ ρ := by
    rw [setAverage_eq, Real.volume_real_Ioo_of_le hsd.le, smul_eq_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsd.le] at haverage
    have hlen : d0 - s0 = ρ / 2 := by dsimp only [s0, d0]; ring
    rw [hlen] at haverage
    have hh := mul_le_mul_of_nonneg_left hown
      (inv_nonneg.mpr (show 0 ≤ ρ / 2 by linarith only [hρ.1]))
    have hnum : (ρ / 2)⁻¹ * (ρ ^ 2 / 8) ≤ ρ := by
      field_simp
      nlinarith only [hρ.1]
    exact haverage.trans (hh.trans hnum)
  have hscc : s ∈ Icc s0 d0 := ⟨hs.1.le, hs.2.le⟩
  have has' : a < s := has.trans_lt hs.1
  have hsT : s < T := hs.2.trans hdT
  have henergyown : (∫ x, Q s x ∂νi s) ≤ 3 * ρ := by
    let : IsProbabilityMeasure (νi s) :=
      hK.isProbabilityMeasure_conjugate has'.le (hsT.le.trans hTU) hUb q
    have hQi : Integrable (Q s) (νi s) :=
      (continuousOn_univ.mp (hQc.uncurry_left s hscc)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hei : Integrable (e s) (νi s) :=
      (continuousOn_univ.mp (hec.uncurry_left s hscc)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hh := integral_mono hQi (hei.add (integrable_const qbar)) (fun x => by
      have hb := le_abs_self (Q s x - qbar)
      change Q s x ≤ e s x + qbar
      dsimp only [e]
      linarith only [hb])
    simp only [Pi.add_apply, integral_add hei (integrable_const qbar), integral_const,
      probReal_univ, one_smul] at hh
    linarith only [hh, herror, hqcap]
  refine ⟨c, hc, hGc, hGi, ⟨hq0, hqcap⟩, heclamp, hec,
    hE1c.integrableOn_Icc, hE2c.integrableOn_Icc, hE1, hE2,
    hXprofile.integrableOn_Icc, hXbound, hmeasure, hownc, howni, hown,
    s, hs, has', hcarrier ⟨has'.le, hsT.le.trans hTb⟩,
    hflow ⟨has', hsT.trans_le hTb⟩, ?_, ?_, ?_, ?_, ?_, herror, henergyown⟩
  · dsimp only [d0] at hs
    linarith only [hs.2, hTU]
  · dsimp only [s0] at hs
    linarith only [hs.1, hUT, hρ.1]
  · dsimp only [d0] at hs
    linarith only [hs.2, hTV]
  · dsimp only [s0] at hs
    linarith only [hs.1, hVT, hρ.1]
  · exact abs_le.mpr ⟨by linarith only [hgapV, hTU], by linarith only [hgapU, hTV]⟩

end RicciFlow.Bamler.Structure

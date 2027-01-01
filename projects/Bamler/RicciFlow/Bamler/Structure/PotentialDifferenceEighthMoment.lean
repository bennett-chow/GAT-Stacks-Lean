/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialDifferencePotentialIntegral
import RicciFlow.Bamler.Structure.WeightedPotentialMoments
import RicciFlow.Bamler.Structure.PotentialDifferenceParameters
import RicciFlow.Bamler.Structure.CrossPoleLongMeasureTransfer

/-! # The actual two-pole eighth potential moment is uniformly bounded -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- A numerical bound independent of the selfsimilarity parameter. -/
def potentialDifferenceEighthMomentBound (n : ℕ) (Y D β θ L : ℝ) : ℝ :=
  16384 * (L - θ) *
    ((L + β⁻¹) ^ 8 * crossPoleTransferBound n (Y + 1) D β θ *
      weightedPotentialMomentBound n Y 8 + L ^ 8 * selfsimilarPotentialMomentBound n Y 8 +
      β⁻¹ ^ 8 * ((n : ℝ) / 2 + |Y|) ^ 8)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original two selfsimilar poles, Nash anchors and common-time
Wasserstein comparison give a uniform eighth-potential-moment bound for the actual
potential-difference function on the full longer band at unit radius.
All moment and integrability inputs are produced from these hypotheses. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_eighth_moment_on_long_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ Y D β θ L w : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (hθ : 0 < θ) (hlength : θ ≤ L) (horder : T ≤ U)
    (hsmall : δ ≤ potentialDifferenceTransferThreshold (Module.finrank ℝ E) Y D β θ L)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hsep : |T - U| ≤ β⁻¹) (hw : w ∈ Icc (T - β⁻¹) T) :
    let hδtr := hsmall.trans (min_le_left _ _)
    let hδβ := (hδtr.trans (min_le_left _ _)).trans
      (crossPoleTransferThreshold_pos_le (Module.finrank ℝ E) (Y + 1) D hβ hθ).2.1
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
      (by simpa only [one_pow, mul_one] using hsep)
      (by simpa only [min_eq_left horder, one_pow, mul_one] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 hUb q)).toReal ≤ D →
    let u := kernelPotentialDifference S.base.metric K T U 1 p q
    let R := fun t => ∫ x, (u t x) ^ 8
        ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn R (Icc (T - L) (T - θ)) ∧
      (∫ t in (T - L)..(T - θ), R t) ≤
        potentialDifferenceEighthMomentBound (Module.finrank ℝ E) Y D β θ L := by
  dsimp only
  intro hD
  let n := Module.finrank ℝ E
  let η := twoPoleInnerBand θ L β⁻¹
  let C := crossPoleTransferBound n (Y + 1) D β θ
  let α := crossPoleTransferExponent n
  have hη := twoPoleInnerBand_spec hθ L β⁻¹
  have hδtr : δ ≤ crossPoleLongTransferThreshold n Y D β θ L :=
    hsmall.trans (min_le_left _ _)
  have hδη : δ ≤ η / 2 := hsmall.trans (min_le_right _ _)
  have hgap : U - T ≤ β⁻¹ := by linarith only [(abs_le.mp hsep).1]
  have hbands := two_pole_long_band_subset_inner_bands (L := L) hθ horder hgap
  have hν := h.conjugate_measure_le_later_weighted_on_long_band hS hK hg hflow hcarrier
    ha hTb hUb hβ hθ horder hδtr hanchor hsep hw q hD
  have haU : a ≤ splittingStart U δ 1 :=
    ha.trans (sub_le_sub_right horder (δ⁻¹ * (1 : ℝ) ^ 2))
  have hflowT : Ioo a T ⊆ J.regular := fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩
  have hflowU : Ioo a U ⊆ J.regular := fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩
  have hcarrierT : Icc a T ⊆ J.carrier := fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩
  have hcarrierU : Icc a U ⊆ J.carrier := fun t ht => hcarrier ⟨ht.1, ht.2.trans hUb⟩
  have hsd : T - L ≤ T - θ := sub_le_sub_left hlength T
  have hdT : T - θ < T := sub_lt_self T hθ
  have hdU : T - θ < U := hdT.trans_le horder
  have hα := crossPoleTransferExponent_spec n
  have hα' : α ∈ Icc (0 : ℝ) (1 / (5120 * ((n : ℝ) + 2))) := ⟨hα.1.1.le, hα.2⟩
  have hδε : δ ≤ η := hδη.trans (by linarith only [hη.1.1])
  have haη : a ≤ splittingStart T η 1 :=
    ha.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ h.epsilon_pos hδε) (sq_nonneg (1 : ℝ))) T)
  have has : a ≤ T - L := haη.trans (hbands.1 (left_mem_Icc.mpr hsd)).1
  have hC : 0 ≤ C := (crossPoleTransferBound_pos _ _ _ _ _).le
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hαquarter : α ∈ Icc (0 : ℝ) (1 / 4) := by
    refine ⟨hα'.1, hα'.2.trans ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < 5120 * ((n : ℝ) + 2))).mpr
    nlinarith only [hn]
  let W := pointedNashEntropy S.base.metric K (U - 1) U q
  have hW : W ≤ 0 := by
    have hinv : 1 ≤ δ⁻¹ := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
    have ha' : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
    have hscale : (1 : ℝ) ∈ Ioc 0 (U - a) :=
      ⟨by norm_num, by linarith only [ha', hinv, horder]⟩
    exact pointedNashEntropy_nonpos S hS hK hg hUb hflowU hcarrierU hscale q
  have habsW : |W| ≤ |Y| := by
    rw [abs_of_nonpos hW]
    change -Y ≤ W at hanchorU
    linarith only [hanchorU, le_abs_self Y]
  have hanchorAbs : |(n : ℝ) / 2 + W| ≤ (n : ℝ) / 2 + |Y| := by
    calc
      _ ≤ |(n : ℝ) / 2| + |W| := abs_add_le _ _
      _ = (n : ℝ) / 2 + |W| := by rw [abs_of_nonneg (by positivity)]
      _ ≤ _ := add_le_add le_rfl habsW
  have habs8 (z : ℝ) : |z| ^ 8 = z ^ 8 := by
    calc
      _ = (|z| ^ 2) ^ 4 := by ring
      _ = (z ^ 2) ^ 4 := by rw [sq_abs]
      _ = _ := by ring
  have hanchor8 : ((n : ℝ) / 2 + W) ^ 8 ≤ ((n : ℝ) / 2 + |Y|) ^ 8 := by
    simpa only [habs8] using pow_le_pow_left₀ (abs_nonneg _) hanchorAbs 8
  have hgap0 : 0 ≤ U - T := sub_nonneg.mpr horder
  have hgap8 := pow_le_pow_left₀ hgap0 hgap 8
  have hconstant : (U - T) ^ 8 * ((n : ℝ) / 2 + W) ^ 8 ≤
      β⁻¹ ^ 8 * ((n : ℝ) / 2 + |Y|) ^ 8 :=
    mul_le_mul hgap8 hanchor8
      (by rw [← habs8]; exact pow_nonneg (abs_nonneg _) 8)
      (pow_nonneg (inv_nonneg.mpr hβ.le) 8)
  let B := 16384 * ((L + β⁻¹) ^ 8 * C * weightedPotentialMomentBound n Y 8 +
    L ^ 8 * selfsimilarPotentialMomentBound n Y 8 + β⁻¹ ^ 8 * ((n : ℝ) / 2 + |Y|) ^ 8)
  let u := kernelPotentialDifference S.base.metric K T U 1 p q
  let F := fun t => ∫ x, (u t x) ^ 8 ∂conjugateKernelMeasure S.base.metric K T p t
  have hp (t : ℝ) (ht : t ∈ Icc (T - L) (T - θ)) : F t ≤ B := by
    have hA := (hsecond.weighted_potential_moment_integrable_and_le hS hK hg haU hUb
      hflowU hcarrierU hη.1 hδη hαquarter
      (by simpa only [SolutionOn.family_metric, one_pow] using hanchorU) (hbands.2 ht) 8).2
    have hB := (h.potential_moment_integrable_and_le hS hK hg ha hTb hflowT hcarrierT
      hη.1 hδη (by simpa only [SolutionOn.family_metric, one_pow] using hanchor)
      (hbands.1 ht) 8).2
    simp only [SolutionOn.family_metric, one_pow, habs8] at hA hB
    have hLT : T - t ≤ L := by linarith only [ht.1]
    have hLU : U - t ≤ L + β⁻¹ := by linarith only [ht.1, hgap]
    have hh := kernelPotentialDifference_pow_eight_integrable_and_le_of_measure_le
      (A := weightedPotentialMomentBound n Y 8) (B := selfsimilarPotentialMomentBound n Y 8)
      (C := C) (α := α) hK (has.trans ht.1) (ht.2.trans_lt hdT) (ht.2.trans_lt hdU)
      hTb hUb hLT hLU hC 1 p q (hν t ht)
      (by simpa only [one_pow] using hA) (by simpa only [one_pow] using hB)
    simp only [one_pow] at hh
    refine hh.2.trans ?_
    change _ ≤ 16384 * ((L + β⁻¹) ^ 8 * C * weightedPotentialMomentBound n Y 8 +
      L ^ 8 * selfsimilarPotentialMomentBound n Y 8 + β⁻¹ ^ 8 * ((n : ℝ) / 2 + |Y|) ^ 8)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hconstant) (by norm_num)
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc (T - L) (T - θ) ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn hK hTb hUb 1 p q).mono
      (fun z hz => ⟨⟨has.trans hz.1.1,
        lt_min (hz.1.2.trans_lt hdT) (hz.1.2.trans_lt hdU)⟩, hz.2⟩)
  have hu8c : ContinuousOn (Function.uncurry (fun t x => (u t x) ^ 8))
      (Icc (T - L) (T - θ) ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × M => (u z.1 z.2) ^ 8)
      (Icc (T - L) (T - θ) ×ˢ univ)
    exact hu.continuousOn.pow 8
  have hFc : ContinuousOn F (Icc (T - L) (T - θ)) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT)) hTb p
      (fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩) (fun t x => (u t x) ^ 8)
      hu8c
  have hi := hFc.integrableOn_Icc (μ := volume)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
  have hh := integral_mono_ae hi (integrable_const B) (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hp t ht)
  rw [setIntegral_const] at hh
  change (∫ t in Icc (T - L) (T - θ), F t) ≤
    volume.real (Icc (T - L) (T - θ)) * B at hh
  rw [Real.volume_real_Icc_of_le hsd] at hh
  refine hh.trans_eq ?_
  dsimp only [potentialDifferenceEighthMomentBound, B, C, n]
  ring

end RicciFlow.Bamler.Structure

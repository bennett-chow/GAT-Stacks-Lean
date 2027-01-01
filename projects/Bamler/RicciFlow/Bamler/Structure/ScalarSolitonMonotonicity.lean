/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarSolitonEvolution
import RicciFlow.Bamler.Structure.SelfsimilarInnerSlab
import RicciFlow.Bamler.Structure.WeightedScalarTraceSoliton

/-! # Integrated one-sided scalar-curvature control from almost selfsimilarity -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- Uniform coefficient for the curvature part of scalar almost monotonicity. -/
def scalarSolitonEnergyConstant (n : ℕ) (Y ε : ℝ) : ℝ :=
  (2 * (n : ℝ) ^ 2 + 2 * n + 2) * selfsimilarWeightedEnergyBound n Y ε

theorem scalarSolitonEnergyConstant_nonneg (n : ℕ) (Y ε : ℝ) :
    0 ≤ scalarSolitonEnergyConstant n Y ε := by
  unfold scalarSolitonEnergyConstant
  exact mul_nonneg (by positivity) (selfsimilarWeightedEnergyBound_nonneg n Y ε)

/-- Uniform coefficient absorbing the potential factor at the fixed
improved-L2 exponent; it depends only on dimension and entropy bound. -/
def scalarSolitonPotentialConstant (n : ℕ) (Y : ℝ) : ℝ :=
  let α := 1 / (5120 * ((n : ℝ) + 2))
  let B := weightedPotentialLowerConstant n (Y + 1)
  (B + ((n : ℝ) / 2 + |Y|) + α⁻¹) * Real.exp (α * B)

theorem scalarSolitonPotentialConstant_nonneg (n : ℕ) (Y : ℝ) :
    0 ≤ scalarSolitonPotentialConstant n Y := by
  unfold scalarSolitonPotentialConstant weightedPotentialLowerConstant
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar-curvature expectation has a one-sided difference
bound for every positive Young coefficient, uniformly for all ordered
times in the target band. All energy and integrability inputs are derived
from the original almost-selfsimilarity and Nash anchor. -/
theorem IsAlmostSelfsimilar.integral_tau_scalar_le_add_young
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r β Y t₁ t₂ : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2) (hβ : 0 < β)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (ht₁ : t₁ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (ht₂ : t₂ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (horder : t₁ ≤ t₂) :
    (∫ x, (T - t₁) * metricScalarAt (S.family.metric t₁) x
      ∂conjugateKernelMeasure S.family.metric K T p t₁) ≤
    (∫ x, (T - t₂) * metricScalarAt (S.family.metric t₂) x
      ∂conjugateKernelMeasure S.family.metric K T p t₂) +
      β * scalarSolitonEnergyConstant (Module.finrank ℝ E) Y ε + 3 * δ / β +
      scalarSolitonPotentialConstant (Module.finrank ℝ E) Y * ε⁻¹ *
        weightedScalarTraceSolitonError (Module.finrank ℝ E) Y ε δ := by
  let n : ℝ := Module.finrank ℝ E
  let α : ℝ := 1 / (5120 * (n + 2))
  let B := weightedPotentialLowerConstant (Module.finrank ℝ E) (Y + 1)
  let κ := scalarSolitonPotentialConstant (Module.finrank ℝ E) Y
  let c := 2 * n ^ 2 + 2 * n + 2
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let f := fun t => kernelPotential S.family.metric K t T p
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let q := fun t => normGradSqFun (S.family.metric t) (f t)
  let Asq := fun t x => normSq0S (S.family.metric t) x 2 (metricRicciAt (S.family.metric t) x)
  let Hsq := fun t x => normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (f t) x)
  let G := fun t => ∫ x, (T - t) * Asq t x + (T - t) * Hsq t x + q t x +
    (T - t) * (q t x) ^ 2 + 1 / (T - t) + 1 / (T - t) ∂ν t
  let D := fun t => ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x ∂ν t
  let C := fun t x => (T - t) *
    (laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x - q t x) +
      f t x - n / 2 - W
  let F := fun t => ∫ x, |C t x| * Real.exp (α * f t x) ∂ν t
  let P := fun t => ∫ x, (T - t) * metricScalarAt (S.family.metric t) x ∂ν t
  let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hα : 0 < α := by dsimp only [α]; positivity
  have hαmem : α ∈ Icc (0 : ℝ) (1 / (5120 * (n + 2))) := ⟨hα.le, le_rfl⟩
  have hB : 0 ≤ B := le_max_left _ _
  have hκ : 0 ≤ κ := scalarSolitonPotentialConstant_nonneg _ _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hδε : δ < ε := by linarith only [hsmall, hε.1]
  have hs : a < splittingStart T ε r := ha.trans_lt
    (sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 h.epsilon_pos).mpr hδε) hr2) T)
  obtain ⟨hband, hdT⟩ := splitting_time_order (T := T) hε.1 hε.2 h.radius_pos
  have htime (t : ℝ) (ht : t ∈ band) : t ∈ Ioo a T :=
    ⟨hs.trans_le ht.1, ht.2.trans_lt hdT⟩
  have hτ (t : ℝ) (ht : t ∈ band) : 0 < T - t := sub_pos.mpr (htime t ht).2
  have hdomain : Icc t₁ t₂ ⊆ band := Icc_subset_Icc ht₁.1 ht₂.2
  have hri : r ^ 2 ≤ T - a := by
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
    have hh := mul_le_mul_of_nonneg_right hi hr2.le
    dsimp only [splittingStart] at ha
    nlinarith only [hh, ha]
  have hW0 : W ≤ 0 := pointedNashEntropy_nonpos S hS hK hg hTb hflow hcarrier ⟨hr2, hri⟩ p
  have hW : |W| ≤ |Y| := by
    rw [abs_of_nonpos hW0]
    linarith only [hanchor, le_abs_self Y]
  have hanchorabs : |n / 2 + W| ≤ n / 2 + |Y| := by
    calc
      _ ≤ |n / 2| + |W| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg (by positivity : 0 ≤ n / 2)]; exact add_le_add le_rfl hW
  have hκ' : (B + |n / 2 + W| + α⁻¹) * Real.exp (α * B) ≤ κ :=
    mul_le_mul_of_nonneg_right (by linarith only [hanchorabs]) (Real.exp_pos _).le
  obtain ⟨hGi0, hGb0⟩ := h.weighted_energy_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall (α := 0) ⟨le_rfl, hα.le⟩ hanchor
  have hGi : IntegrableOn G band := by
    simpa only [G, Asq, Hsq, q, f, ν, mul_zero, zero_mul, Real.exp_zero, mul_one] using hGi0
  have hGb : (∫ t in band, G t) ≤ selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε := by
    simpa only [G, Asq, Hsq, q, f, ν, mul_zero, zero_mul, Real.exp_zero, mul_one] using hGb0
  have hDc := integral_exp_kernelPotential_soliton_energy_continuousOn S hS hK hg hs.le
    hband hdT hTb (fun t ht => hcarrier ⟨(htime t ht).1.le, (htime t ht).2.le⟩) p 0
  have hDi : IntegrableOn D band := by
    simpa only [D, ν, mul_zero, zero_mul, Real.exp_zero, mul_one] using hDc.integrableOn_Icc
  have hDb : (∫ t in band, D t) ≤ δ :=
    h.integral_tensor_defect_le hS hK hg ha hTb hδε.le hε.2
  have hFeq : F = (fun t => ∫ x,
      |perelmanDifferentialBracket (S.family.metric t) (T - t) (f t) x - W -
        1 * kernelSolitonTrace S.family.metric K t T p x| * Real.exp (α * f t x) ∂ν t) := by
    funext t
    apply integral_congr_ae
    filter_upwards with x
    congr 2
    dsimp only [C, q, perelmanDifferentialBracket, kernelSolitonTrace, f, n]
    ring
  have hFi : IntegrableOn F band := by
    rw [hFeq]
    exact (h.weighted_scalar_trace_error_integrable_and_le hS hK hg ha hTb hflow hcarrier
      hε hsmall hαmem hanchor 1).1
  have hFb : r⁻¹ ^ 2 * (∫ t in band, F t) ≤
      weightedScalarTraceSolitonError (Module.finrank ℝ E) Y ε δ := by
    have hh := (h.integral_exp_scalar_soliton_errors_le hS hK hg ha hTb hflow hcarrier
      hε hsmall hαmem hanchor).1
    simpa only [F, C, q, f, ν, n, W, neg_add_eq_sub] using hh
  have hG0 (t : ℝ) (ht : t ∈ band) : 0 ≤ G t := by
    apply integral_nonneg
    intro x
    have hR := normSq0S_nonneg (S.family.metric t) x 2 (metricRicciAt (S.family.metric t) x)
    have hH := normSq0S_nonneg (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (f t) x)
    have hq : 0 ≤ q t x := metric_inner_self_nonneg _ _ _
    have hp := hτ t ht
    dsimp only [Asq, Hsq]
    positivity
  have hD0 (t : ℝ) (ht : t ∈ band) : 0 ≤ D t :=
    integral_nonneg (fun x => mul_nonneg (hτ t ht).le (kernelSolitonDefectSq_nonneg _ _ _ _ _ _))
  have hF0 (t : ℝ) : 0 ≤ F t :=
    integral_nonneg (fun x => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  have hPd (t : ℝ) (ht : t ∈ band) : DifferentiableAt ℝ P t :=
    (integral_kernel_tau_scalar_hasDerivAt S hS hflow hg hK (htime t ht) hTb p).differentiableAt
  have hpoint (t : ℝ) (ht : t ∈ band) :
      -β * c * G t - (3 / β) * D t - (κ / (ε * r ^ 2)) * F t ≤ deriv P t := by
    let A := fun x => (T - t) * (Asq t x + (1 + 2 * n) * (q t x) ^ 2 + 2 * n ^ 2 * Hsq t x)
    have hf := kernelPotential_contMDiff hK (htime t ht).1.le (htime t ht).2 hTb p
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime t ht).1.le (htime t ht).2.le hTb p
    have hR := (Tensor.RSTensor.normSq0S_smooth (S.family.metric t)
      (metricRicci (S.family.metric t))).continuous
    have hH := (normSq_hessTensorAt_contMDiff (S.family.metric t) hf).continuous
    have hq := (normGradSqFun_contMDiff (S.family.metric t) hf).continuous
    have hi {v : M → ℝ} (hv : Continuous v) : Integrable v (ν t) :=
      hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hA : Continuous A := continuous_const.mul
      ((hR.add (continuous_const.mul (hq.pow 2))).add (continuous_const.mul hH))
    have hG : Continuous (fun x => (T - t) * Asq t x + (T - t) * Hsq t x + q t x +
        (T - t) * (q t x) ^ 2 + 1 / (T - t) + 1 / (T - t)) :=
      (((((continuous_const.mul hR).add (continuous_const.mul hH)).add hq).add
        (continuous_const.mul (hq.pow 2))).add continuous_const).add continuous_const
    have hAG : (∫ x, A x ∂ν t) ≤ c * G t := by
      rw [← integral_const_mul]
      apply integral_mono (hi hA) ((hi hG).const_mul c)
      intro x
      have hR0 : 0 ≤ (T - t) * Asq t x := mul_nonneg (hτ t ht).le (normSq0S_nonneg _ _ _ _)
      have hH0 : 0 ≤ (T - t) * Hsq t x := mul_nonneg (hτ t ht).le (normSq0S_nonneg _ _ _ _)
      have hq0 : 0 ≤ q t x := metric_inner_self_nonneg _ _ _
      have hq20 : 0 ≤ (T - t) * (q t x) ^ 2 := mul_nonneg (hτ t ht).le (sq_nonneg _)
      have hi0 : 0 ≤ 1 / (T - t) := one_div_nonneg.mpr (hτ t ht).le
      have hcR : 1 ≤ c := by dsimp only [c]; nlinarith only [hn, sq_nonneg n]
      have hcH : 2 * n ^ 2 ≤ c := by dsimp only [c]; linarith only [hn]
      have hcq : 1 + 2 * n ≤ c := by dsimp only [c]; nlinarith only [sq_nonneg n]
      have h1 := mul_le_mul_of_nonneg_right hcR hR0
      have h2 := mul_le_mul_of_nonneg_right hcH hH0
      have h3 := mul_le_mul_of_nonneg_right hcq hq20
      have h4 := mul_nonneg hc hq0
      have h5 := mul_nonneg hc hi0
      dsimp only [A]
      nlinarith only [h1, h2, h3, h4, h5]
    have hτmin : ε * r ^ 2 ≤ T - t := by
      dsimp only [band, splittingEnd] at ht
      linarith only [ht.2]
    have hκτ : ((B + |n / 2 + W| + α⁻¹) * Real.exp (α * B)) / (T - t) ≤
        κ / (ε * r ^ 2) :=
      (div_le_div_of_nonneg_right hκ' (hτ t ht).le).trans
        (div_le_div_of_nonneg_left hκ (mul_pos hε.1 hr2) hτmin)
    have he := deriv_integral_kernel_tau_scalar_ge_young S hS hflow hg hK (htime t ht) hTb p
      hα hβ hB (fun x =>
        h.kernelPotential_ge hS hK hg ha hTb hflow hcarrier hε hsmall hanchor ht x) W
    change -β * (∫ x, A x ∂ν t) - (3 / β) * D t -
      ((B + |n / 2 + W| + α⁻¹) * Real.exp (α * B) / (T - t)) * F t ≤ deriv P t at he
    have hA' := mul_le_mul_of_nonneg_left hAG hβ.le
    have hF' := mul_le_mul_of_nonneg_right hκτ (hF0 t)
    linarith only [he, hA', hF']
  let L := fun t => -β * c * G t - (3 / β) * D t - (κ / (ε * r ^ 2)) * F t
  have hLi : IntegrableOn L band :=
    ((hGi.const_mul (-β * c)).sub (hDi.const_mul (3 / β))).sub (hFi.const_mul _)
  have hFTC : (∫ t in t₁..t₂, L t) ≤ P t₂ - P t₁ :=
    intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le horder
      (fun t ht => (hPd t (hdomain ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hPd t (hdomain (Ioo_subset_Icc_self ht))).hasDerivAt.hasDerivWithinAt)
      (hLi.mono_set hdomain) (fun t ht => hpoint t (hdomain (Ioo_subset_Icc_self ht)))
  have hm {v : ℝ → ℝ} (hvi : IntegrableOn v band) (hv0 : ∀ t ∈ band, 0 ≤ v t) :
      (∫ t in Icc t₁ t₂, v t) ≤ ∫ t in band, v t := by
    apply setIntegral_mono_set hvi
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hv0 t ht
    · exact Filter.Eventually.of_forall hdomain
  have hGsub := (hm hGi hG0).trans hGb
  have hDsub := (hm hDi hD0).trans hDb
  have hFsub := mul_le_mul_of_nonneg_left (hm hFi (fun t _ => hF0 t)) (sq_nonneg r⁻¹)
  have hFsub' := hFsub.trans hFb
  have hGfinal := mul_le_mul_of_nonneg_left hGsub (mul_nonneg hβ.le hc)
  have hDfinal := mul_le_mul_of_nonneg_left hDsub (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hβ.le)
  have hFfinal := mul_le_mul_of_nonneg_left hFsub' (mul_nonneg hκ (inv_nonneg.mpr hε.1.le))
  have hcancel : κ * ε⁻¹ * r⁻¹ ^ 2 = κ / (ε * r ^ 2) := by ring
  have hsplit : (∫ t in t₁..t₂, L t) = -β * c * (∫ t in Icc t₁ t₂, G t) -
      (3 / β) * (∫ t in Icc t₁ t₂, D t) - (κ / (ε * r ^ 2)) * (∫ t in Icc t₁ t₂, F t) := by
    rw [intervalIntegral.integral_of_le horder, ← integral_Icc_eq_integral_Ioc]
    dsimp only [L]
    erw [integral_sub (((hGi.mono_set hdomain).const_mul (-β * c)).sub
      ((hDi.mono_set hdomain).const_mul (3 / β))) ((hFi.mono_set hdomain).const_mul _),
      integral_sub ((hGi.mono_set hdomain).const_mul (-β * c))
        ((hDi.mono_set hdomain).const_mul (3 / β))]
    simp only [integral_const_mul]
  rw [hsplit] at hFTC
  rw [← mul_assoc, hcancel] at hFfinal
  change P t₁ ≤ P t₂ + β * scalarSolitonEnergyConstant (Module.finrank ℝ E) Y ε +
    3 * δ / β + κ * ε⁻¹ * weightedScalarTraceSolitonError (Module.finrank ℝ E) Y ε δ
  unfold scalarSolitonEnergyConstant
  change P t₁ ≤ P t₂ + β * (c * selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε) +
    3 * δ / β + κ * ε⁻¹ * weightedScalarTraceSolitonError (Module.finrank ℝ E) Y ε δ
  simp only [div_eq_mul_inv] at hFTC hFfinal hDfinal ⊢
  nlinarith only [hFTC, hGfinal, hDfinal, hFfinal]

end RicciFlow.Bamler.Structure

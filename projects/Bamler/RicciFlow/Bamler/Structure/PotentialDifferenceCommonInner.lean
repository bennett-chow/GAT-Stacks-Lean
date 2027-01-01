/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceLargeBudget
import RicciFlow.Bamler.Structure.PotentialDifferenceSmallBudget
import RicciFlow.Bamler.Structure.GradientInnerAlmostConstant

/-! # Almost constant gradient pairings from common-time transport -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- A uniform pairing threshold for the actual common-time distance D
and arbitrary positive transport parameter beta. -/
def potentialDifferenceCommonInnerThreshold (n : ℕ) (Y D β θ ξ : ℝ) : ℝ :=
  let A := potentialDifferenceLargeBudgetBound n Y D β θ θ⁻¹
  let ρ := gradientInnerAlmostConstantThreshold n Y θ A (θ * ξ)
  min (potentialDifferenceHessianThreshold n Y D β θ θ⁻¹ 1)
    (potentialDifferenceSmallBudgetThreshold n Y D β θ θ⁻¹ ρ)

/-- The threshold is positive and allows the original selfsimilarity
parameter to be enlarged to the scalar pairing tolerance. -/
theorem potentialDifferenceCommonInnerThreshold_spec (n : ℕ) (Y D : ℝ)
    {β θ ξ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hξ : 0 < ξ) :
    let A := potentialDifferenceLargeBudgetBound n Y D β θ θ⁻¹
    let ρ := gradientInnerAlmostConstantThreshold n Y θ A (θ * ξ)
    0 < potentialDifferenceCommonInnerThreshold n Y D β θ ξ ∧
      potentialDifferenceCommonInnerThreshold n Y D β θ ξ ≤ ρ := by
  dsimp only
  let A := potentialDifferenceLargeBudgetBound n Y D β θ θ⁻¹
  let ρ := gradientInnerAlmostConstantThreshold n Y θ A (θ * ξ)
  have hρ : 0 < ρ := gradientInnerAlmostConstantThreshold_pos n Y A hθ (mul_pos hθ hξ)
  have hlarge := (potentialDifferenceHessianThreshold_spec n Y D θ⁻¹ hβ hθ
    (by norm_num : (0 : ℝ) < 1)).1
  have hsmall := potentialDifferenceSmallBudgetThreshold_spec n Y D θ⁻¹ hβ hθ hρ
  exact ⟨lt_min hlarge hsmall.1,
    (min_le_right _ _).trans (hsmall.2.1.trans (min_le_left _ _))⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Three original unit-scale selfsimilar poles with actual common-time
transport bounds have almost constant pairings of their potential-difference
gradients. The uniform constant is selected before the poles. No centering,
Gram data, integrability or weighted comparison is supplied by the caller. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_gradient_inner_of_common_transport
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U V δ Y D β θ ξ w : ℝ} {p q z : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p)
    (hU : IsAlmostSelfsimilar S K U δ 1 q) (hV : IsAlmostSelfsimilar S K V δ 1 z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b) (hVb : V ≤ b)
    (hβ : 0 < β) (hθ : θ ∈ Ioc (0 : ℝ) 1) (hξ : 0 < ξ) (hTU : T ≤ U) (hTV : T ≤ V)
    (hsmall : δ ≤ potentialDifferenceCommonInnerThreshold (Module.finrank ℝ E) Y D β θ ξ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hanchorV : -Y ≤ pointedNashEntropy S.base.metric K (V - 1) V z)
    (hsepU : |T - U| ≤ β⁻¹) (hsepV : |T - V| ≤ β⁻¹)
    (hw : w ∈ Icc (T - β⁻¹) T) :
    let hδlarge := hsmall.trans (min_le_left _ _)
    let hδcap := hδlarge.trans
      (potentialDifferenceHessianThreshold_spec (Module.finrank ℝ E) Y D θ⁻¹ hβ hθ.1
        (by norm_num : (0 : ℝ) < 1)).2.1
    let hδtransfer := hδcap.trans (min_le_left _ _)
    let hδtr := hδtransfer.trans (min_le_left _ _)
    let hδβ := (hδtr.trans (min_le_left _ _)).trans
      (crossPoleTransferThreshold_pos_le (Module.finrank ℝ E) (Y + 1) D hβ hθ.1).2.1
    let haw := (distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
      (by simpa only [one_pow, mul_one] using hsepU)
      (by simpa only [min_eq_left hTU, one_pow, mul_one] using hw)).1
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw.2 hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (hw.2.trans hTU) hUb q)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw.2 hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (hw.2.trans hTV) hVb z)).toReal ≤ D →
    let g := S.base.metric
    let u := kernelPotentialDifference g K T U 1 p q
    let v := kernelPotentialDifference g K T V 1 p z
    let ν := fun t => conjugateKernelMeasure g K T p t
    ∃ q₀ : ℝ,
      let F := fun t x => |(g t).inner x (gradFun (g t) (u t) x)
        (gradFun (g t) (v t) x) - q₀|
      IntegrableOn (fun t => ∫ x, (T - t)⁻¹ * F t x ∂ν t) (Icc (T - θ⁻¹) (T - θ)) ∧
      (∫ t in (T - θ⁻¹)..(T - θ), ∫ x, (T - t)⁻¹ * F t x ∂ν t) ≤ θ * ξ ∧
      IntegrableOn (fun t => ∫ x, F t x ∂ν t) (Icc (T - θ⁻¹) (T - θ)) ∧
      (∫ t in (T - θ⁻¹)..(T - θ), ∫ x, F t x ∂ν t) ≤ ξ := by
  dsimp only
  intro hDU hDV
  let n := Module.finrank ℝ E
  let A := potentialDifferenceLargeBudgetBound n Y D β θ θ⁻¹
  let ρ := gradientInnerAlmostConstantThreshold n Y θ A (θ * ξ)
  let u := kernelPotentialDifference S.base.metric K T U 1 p q
  let v := kernelPotentialDifference S.base.metric K T V 1 p z
  have hρ : 0 < ρ := gradientInnerAlmostConstantThreshold_pos n Y A hθ.1 (mul_pos hθ.1 hξ)
  have hρcap : ρ ≤ 1 / 8 := min_le_left _ _
  have hδρ : δ ≤ ρ := hsmall.trans
    (potentialDifferenceCommonInnerThreshold_spec n Y D hβ hθ.1 hξ).2
  have hδlarge : δ ≤ potentialDifferenceHessianThreshold n Y D β θ θ⁻¹ 1 :=
    hsmall.trans (min_le_left _ _)
  have hδsmall : δ ≤ potentialDifferenceSmallBudgetThreshold n Y D β θ θ⁻¹ ρ :=
    hsmall.trans (min_le_right _ _)
  have hlength : θ ≤ θ⁻¹ := hθ.2.trans ((one_le_inv₀ hθ.1).mpr hθ.2)
  have hbu := h.kernelPotentialDifference_small_budget_on_long_band hU hS hK hg
    hflow hcarrier ha hTb hUb hβ hθ.1 hρ hlength hTU hδsmall hanchor hanchorU hsepU hw hDU
  have hbv := h.kernelPotentialDifference_small_budget_on_long_band hV hS hK hg
    hflow hcarrier ha hTb hVb hβ hθ.1 hρ hlength hTV hδsmall hanchor hanchorV hsepV hw hDV
  have hAu := h.kernelPotentialDifference_large_budget_on_long_band hU hS hK hg
    hflow hcarrier ha hTb hUb hβ hθ.1 hlength hTU hδlarge hanchor hanchorU hsepU hw hDU
  have hAv := h.kernelPotentialDifference_large_budget_on_long_band hV hS hK hg
    hflow hcarrier ha hTb hVb hβ hθ.1 hlength hTV hδlarge hanchor hanchorV hsepV hw hDV
  have hρsmall : ρ < 1 := hρcap.trans_lt (by norm_num)
  have hbase := h.mono hδρ hρsmall
  have haρ : a ≤ splittingStart T ρ 1 := ha.trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδρ)
      (sq_nonneg (1 : ℝ))) T)
  have hρ₁ : ρ ≤ continuousGradientAlmostConstantThreshold n Y θ (256 * A)
      (2 * (θ * ξ)) / 4 := min_le_right _ _
  have hρ₂ : continuousGradientAlmostConstantThreshold n Y θ (256 * A)
      (2 * (θ * ξ)) ≤ θ / 2 := min_le_left _ _
  have hδθ : δ ≤ θ := hδρ.trans (by linarith only [hρ₁, hρ₂, hθ.1])
  have has : a ≤ T - θ⁻¹ := by
    have hh := ha.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ h.epsilon_pos hδθ) (sq_nonneg (1 : ℝ))) T)
    simpa only [splittingStart, one_pow, mul_one] using hh
  have hsd : T - θ⁻¹ ≤ T - θ := sub_le_sub_left hlength T
  have hdT : T - θ < T := sub_lt_self T hθ.1
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc (T - θ⁻¹) (T - θ) ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn hK hTb hUb 1 p q).mono
      (prod_mono (fun t ht => ⟨has.trans ht.1,
        lt_min (ht.2.trans_lt hdT) ((ht.2.trans_lt hdT).trans_le hTU)⟩) Subset.rfl)
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v)
      (Icc (T - θ⁻¹) (T - θ) ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn hK hTb hVb 1 p z).mono
      (prod_mono (fun t ht => ⟨has.trans ht.1,
        lt_min (ht.2.trans_lt hdT) ((ht.2.trans_lt hdT).trans_le hTV)⟩) Subset.rfl)
  have hflowT : Ioo a T ⊆ J.regular := fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩
  have hcarrierT : Icc a T ⊆ J.carrier := fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩
  have hband : Icc (T - θ⁻¹) (T - θ) ⊆
      Icc (splittingStart T θ 1) (splittingEnd T θ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, Subset.rfl]
  obtain ⟨q₀, hwi, hwb, hoi, hob⟩ := hbase.gradient_inner_almost_constant hS hK hg haρ hTb
    hflowT hcarrierT hθ.1 (mul_pos hθ.1 hξ) (le_refl ρ)
    (by simpa only [SolutionOn.family_metric, one_pow] using hanchor) hsd hband u v hu hv
    hbu hbv hAu hAv
  refine ⟨q₀, hwi, hwb, hoi, ?_⟩
  simpa only [SolutionOn.family_metric, one_pow, mul_one, ← mul_assoc,
    inv_mul_cancel₀ hθ.1.ne', one_mul] using hob

end RicciFlow.Bamler.Structure

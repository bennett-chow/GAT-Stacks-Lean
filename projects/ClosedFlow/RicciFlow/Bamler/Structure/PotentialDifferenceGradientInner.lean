/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceInnerParameters
import RicciFlow.Bamler.Structure.GradientInnerAlmostConstant

/-! # Almost constant gradient pairings for the actual geometric tests -/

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

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Three original selfsimilar poles and their literal source transport
bounds produce a single almost constant pairing of the two actual
potential-difference gradients. The threshold is uniform over every pole pair. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_gradient_inner_almost_constant
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U V δ Y D θ ξ : ℝ} {p q z : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p)
    (hU : IsAlmostSelfsimilar S K U δ 1 q) (hV : IsAlmostSelfsimilar S K V δ 1 z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b) (hVb : V ≤ b)
    (hθ : θ ∈ Ioc (0 : ℝ) 1) (hξ : 0 < ξ) (hTU : T ≤ U) (hTV : T ≤ V)
    (hsmall : δ ≤ potentialDifferenceInnerThreshold (Module.finrank ℝ E) Y D θ ξ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hanchorV : -Y ≤ pointedNashEntropy S.base.metric K (V - 1) V z)
    (hsepU : |T - U| ≤ 1) (hsepV : |T - V| ≤ 1) :
    let hav : a ≤ T - 10 := by
      have hδ10 : δ ≤ 1 / 10 :=
        (hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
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
  intro hD0 hDU hDV
  let n := Module.finrank ℝ E
  let A := potentialDifferenceLargeBudgetBound n Y (2 * D) 1 θ θ⁻¹
  let ρ := gradientInnerAlmostConstantThreshold n Y θ A (θ * ξ)
  let u := kernelPotentialDifference S.base.metric K T U 1 p q
  let v := kernelPotentialDifference S.base.metric K T V 1 p z
  have hρ : 0 < ρ := gradientInnerAlmostConstantThreshold_pos n Y A hθ.1 (mul_pos hθ.1 hξ)
  have hρcap : ρ ≤ 1 / 8 := min_le_left _ _
  have hδρ : δ ≤ ρ := hsmall.trans
    (potentialDifferenceInnerThreshold_spec n Y D hθ.1 hξ).2
  have hδlarge : δ ≤ potentialDifferenceSourceLargeBudgetThreshold n Y D θ θ⁻¹ :=
    hsmall.trans (min_le_left _ _)
  have hδsmall : δ ≤ potentialDifferenceSourceSmallBudgetThreshold n Y D θ θ⁻¹ ρ :=
    hsmall.trans (min_le_right _ _)
  have hlength : θ ≤ θ⁻¹ := hθ.2.trans ((one_le_inv₀ hθ.1).mpr hθ.2)
  have hbu := h.kernelPotentialDifference_small_budget_of_source_transport hU hS hK hg
    hflow hcarrier ha hTb hUb hθ.1 hρ hlength hTU hδsmall hanchor hanchorU hsepU hD0 hDU
  have hbv := h.kernelPotentialDifference_small_budget_of_source_transport hV hS hK hg
    hflow hcarrier ha hTb hVb hθ.1 hρ hlength hTV hδsmall hanchor hanchorV hsepV hD0 hDV
  have hAu := h.kernelPotentialDifference_large_budget_of_source_transport hU hS hK hg
    hflow hcarrier ha hTb hUb hθ.1 hlength hTU hδlarge hanchor hanchorU hsepU hD0 hDU
  have hAv := h.kernelPotentialDifference_large_budget_of_source_transport hV hS hK hg
    hflow hcarrier ha hTb hVb hθ.1 hlength hTV hδlarge hanchor hanchorV hsepV hD0 hDV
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

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceCommonInner
import RicciFlow.Analysis.Heat.Evolving.GradientDifferenceFluctuation
import RicciFlow.Bamler.Entropy.KernelPotentialDifferenceCancellation

/-! # Gradient-difference fluctuation from actual common-time transport -/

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

namespace IsAlmostSelfsimilar

/-- Three selfsimilar poles and their actual common-time transport bounds
produce a continuous squared-gradient fluctuation with integral at most
four times the pairing tolerance. The transport parameter beta and time
are arbitrary in the valid source interval; all regularity is derived. -/
theorem kernelPotentialDifference_sub_gradient_almost_constant_of_common_transport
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
    let F := fun c t => ∫ x,
      |normGradSqFun (g t) (fun y => (U - t) * kernelPotential g K t U q y -
        (V - t) * kernelPotential g K t V z y) x - c|
          ∂conjugateKernelMeasure g K T p t
    ∃ c : ℝ, ContinuousOn (F c) (Icc (T - θ⁻¹) (T - θ)) ∧
      (∫ t in (T - θ⁻¹)..(T - θ), F c t) ≤ 4 * ξ := by
  dsimp only
  intro hDU hDV
  obtain ⟨qii, _, _, _, hii⟩ :=
    h.kernelPotentialDifference_gradient_inner_of_common_transport hU hU hS hK hg hflow hcarrier
      ha hTb hUb hUb hβ hθ hξ hTU hTU hsmall hanchor hanchorU hanchorU
      hsepU hsepU hw hDU hDU
  obtain ⟨qjj, _, _, _, hjj⟩ :=
    h.kernelPotentialDifference_gradient_inner_of_common_transport hV hV hS hK hg hflow hcarrier
      ha hTb hVb hVb hβ hθ hξ hTV hTV hsmall hanchor hanchorV hanchorV
      hsepV hsepV hw hDV hDV
  obtain ⟨qij, _, _, _, hij⟩ :=
    h.kernelPotentialDifference_gradient_inner_of_common_transport hU hV hS hK hg hflow hcarrier
      ha hTb hUb hVb hβ hθ hξ hTU hTV hsmall hanchor hanchorU hanchorV
      hsepU hsepV hw hDU hDV
  let n := Module.finrank ℝ E
  let A := potentialDifferenceLargeBudgetBound n Y D β θ θ⁻¹
  let ρ := gradientInnerAlmostConstantThreshold n Y θ A (θ * ξ)
  have hδρ : δ ≤ ρ := hsmall.trans
    (potentialDifferenceCommonInnerThreshold_spec n Y D hβ hθ.1 hξ).2
  have hρ₁ : ρ ≤ continuousGradientAlmostConstantThreshold n Y θ (256 * A)
      (2 * (θ * ξ)) / 4 := min_le_right _ _
  have hρ₂ : continuousGradientAlmostConstantThreshold n Y θ (256 * A)
      (2 * (θ * ξ)) ≤ θ / 2 := min_le_left _ _
  have hδθ : δ ≤ θ := hδρ.trans (by linarith only [hρ₁, hρ₂, hθ.1])
  have has : a ≤ T - θ⁻¹ := by
    have hh := ha.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ h.epsilon_pos hδθ) (sq_nonneg (1 : ℝ))) T)
    simpa only [splittingStart, one_pow, mul_one] using hh
  have hlength : θ ≤ θ⁻¹ := hθ.2.trans ((one_le_inv₀ hθ.1).mpr hθ.2)
  have hsd : T - θ⁻¹ ≤ T - θ := sub_le_sub_left hlength T
  have hdT : T - θ < T := sub_lt_self T hθ.1
  let u := kernelPotentialDifference S.base.metric K T U 1 p q
  let v := kernelPotentialDifference S.base.metric K T V 1 p z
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
  have hh := gradient_difference_error_continuousOn_and_le hK hg has hsd hdT hTb p u v hu hv
    qii qjj qij hii hjj hij
  let c := qii + qjj - 2 * qij
  let F := fun t => ∫ x, |normGradSqFun (S.base.metric t)
    (fun y => u t y - v t y) x - c| ∂conjugateKernelMeasure S.base.metric K T p t
  let G := fun t => ∫ x, |normGradSqFun (S.base.metric t)
    (fun y => (U - t) * kernelPotential S.base.metric K t U q y -
      (V - t) * kernelPotential S.base.metric K t V z y) x - c|
        ∂conjugateKernelMeasure S.base.metric K T p t
  have he (t : ℝ) (ht : t ∈ Icc (T - θ⁻¹) (T - θ)) : G t = F t := by
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (fun v : ℝ => |v - c|)
      (normGradSq_kernelPotentialDifference_sub_eq hK (has.trans ht.1)
      ((ht.2.trans_lt hdT).trans_le hTU) ((ht.2.trans_lt hdT).trans_le hTV)
      hUb hVb T 1 p q z x).symm
  refine ⟨c, hh.1.congr he, ?_⟩
  calc
    (∫ t in (T - θ⁻¹)..(T - θ), G t) = ∫ t in (T - θ⁻¹)..(T - θ), F t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact he t (by simpa only [uIcc_of_le hsd] using ht)
    _ ≤ ξ + ξ + 2 * ξ := hh.2
    _ = 4 * ξ := by ring

end IsAlmostSelfsimilar

end RicciFlow.Bamler.Structure

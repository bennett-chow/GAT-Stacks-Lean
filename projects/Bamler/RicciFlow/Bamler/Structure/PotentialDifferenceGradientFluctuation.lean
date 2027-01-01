/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceInnerParameters
import RicciFlow.Bamler.Structure.PotentialDifferenceCommonGradientFluctuation

/-! # Almost constant squared differences of the actual test gradients -/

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

/-- Three original selfsimilar poles and their original mixed-time transport
bounds produce an almost constant squared gradient of the difference of
scaled potentials. The error is four times the common pairing budget;
continuity and integrability on the closed band are derived. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_sub_gradient_almost_constant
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
    let F := fun c t => ∫ x,
      |normGradSqFun (g t) (fun y => (U - t) * kernelPotential g K t U q y -
        (V - t) * kernelPotential g K t V z y) x - c|
          ∂conjugateKernelMeasure g K T p t
    ∃ c : ℝ, ContinuousOn (F c) (Icc (T - θ⁻¹) (T - θ)) ∧
      (∫ t in (T - θ⁻¹)..(T - θ), F c t) ≤ 4 * ξ := by
  dsimp only
  intro hD0 hDU hDV
  let n := Module.finrank ℝ E
  have hcommon : δ ≤ potentialDifferenceCommonInnerThreshold n Y (2 * D) 1 θ ξ :=
    le_min ((hsmall.trans (min_le_left _ _)).trans (min_le_right _ _))
      ((hsmall.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ10 : δ ≤ 1 / 10 :=
    (hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)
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
  apply h.kernelPotentialDifference_sub_gradient_almost_constant_of_common_transport
    hU hV hS hK hg hflow hcarrier ha hTb hUb hVb (by norm_num) hθ hξ hTU hTV hcommon
    hanchor hanchorU hanchorV (by simpa only [inv_one] using hsepU)
    (by simpa only [inv_one] using hsepV)
    (show T - 1 ∈ Icc (T - (1 : ℝ)⁻¹) T by norm_num)
  · simpa only [one_pow, mul_one] using hDU'
  · simpa only [one_pow, mul_one] using hDV'

end RicciFlow.Bamler.Structure

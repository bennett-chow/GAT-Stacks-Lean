/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialDifferenceHessianIntegral
import RicciFlow.Bamler.Structure.WeightedTensorSolitonSubband
import RicciFlow.Bamler.Structure.PotentialDifferenceHessianParameters
import RicciFlow.Bamler.Structure.CrossPoleLongMeasureTransfer

/-! # Vanishing Hessian defect with the exact Ricci remainder -/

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

/-- Original two-pole data bound the actual Hessian energy by a vanishing
soliton error and the squared pole-time gap times the actual Ricci energy.
The latter remains explicit for the small-gap/almost-static argument. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_hessian_error_on_long_band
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
    let g := S.base.metric
    let u := kernelPotentialDifference g K T U 1 p q
    let H := fun t => ∫ x, normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
      ∂conjugateKernelMeasure g K T p t
    IntegrableOn H (Icc (T - L) (T - θ)) ∧
      (∫ t in (T - L)..(T - θ), H t) ≤
        potentialDifferenceHessianError (Module.finrank ℝ E) Y D β θ L δ +
          2 * (T - U) ^ 2 * (∫ t in (T - L)..(T - θ),
            ∫ x, normSq0S (g t) x 2 (metricRicciAt (g t) x)
              ∂conjugateKernelMeasure g K T p t) := by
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
  have hA := (hsecond.weighted_tensor_sq_time_error_on_subband hS hK hg haU hUb hflowU hcarrierU
    hη.1 hδη hα' (by simpa only [SolutionOn.family_metric, one_pow] using hanchorU)
    hsd hbands.2).2
  have hB := (h.weighted_tensor_sq_time_error_on_subband hS hK hg ha hTb hflowT hcarrierT
    hη.1 hδη ⟨le_rfl, by positivity⟩
    (by simpa only [SolutionOn.family_metric, one_pow] using hanchor) hsd hbands.1).2
  simp only [SolutionOn.family_metric, zero_mul, Real.exp_zero, mul_one] at hB
  have hδε : δ ≤ η := hδη.trans (by linarith only [hη.1.1])
  have haη : a ≤ splittingStart T η 1 :=
    ha.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ h.epsilon_pos hδε) (sq_nonneg (1 : ℝ))) T)
  have has : a ≤ T - L := haη.trans (hbands.1 (left_mem_Icc.mpr hsd)).1
  have hC : 0 ≤ C := (crossPoleTransferBound_pos _ _ _ _ _).le
  let Eδ := weightedTensorSolitonError n Y η δ
  have hE : 0 ≤ Eδ := mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (selfsimilarWeightedTensorBound_nonneg _ _ _) zero_le_one)
  have hA' : (∫ t in (T - L)..(T - θ), ∫ x,
      (U - t) ^ 2 * kernelSolitonDefectSq S.base.metric K t U q x *
        Real.exp (α * kernelPotential S.base.metric K t U q x)
          ∂conjugateKernelMeasure S.base.metric K U q t) ≤ (L + β⁻¹) * Eδ :=
    hA.trans (mul_le_mul_of_nonneg_right (by linarith only [hgap]) hE)
  have hB' : (∫ t in (T - L)..(T - θ), ∫ x,
      (T - t) ^ 2 * kernelSolitonDefectSq S.base.metric K t T p x
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤ L * Eδ := by
    simpa only [sub_sub_cancel] using hB
  have hbandcarrier : Icc (T - L) (T - θ) ⊆ J.carrier := fun t ht =>
    hcarrier ⟨has.trans ht.1, (ht.2.trans hdT.le).trans hTb⟩
  have hh := kernelPotentialDifference_hessian_integrable_and_le_of_measure_le S hS hK hg
    has hsd hdT hdU hTb hUb hbandcarrier hC 1 p q hν
  simp only [SolutionOn.family_metric] at hh
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hb := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hA'
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC))
      (mul_le_mul_of_nonneg_left hB' (by norm_num : (0 : ℝ) ≤ 4)))
    (le_refl (2 * (T - U) ^ 2 * (∫ t in (T - L)..(T - θ),
      ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t)))
  refine hb.trans_eq ?_
  dsimp only [potentialDifferenceHessianError, Eδ, C, η, n]
  ring

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceHessianSmall
import RicciFlow.Bamler.Structure.PotentialDifferenceHeatSquare
import RicciFlow.Bamler.Structure.PotentialDifferenceGradientFourth
import RicciFlow.Bamler.Structure.PotentialDifferenceEighthMoment
import RicciFlow.Geometry.Flow.RicciFlow.TimeDerivativeSquareFromResidual
import RicciFlow.Analysis.Heat.Evolving.TestLargeBudgetFromMoments

/-! # The original large test budget for the actual potential difference -/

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

/-- A uniform combined higher-moment budget, independent of selfsimilarity error. -/
def potentialDifferenceLargeBudgetBound (n : ℕ) (Y D β θ L : ℝ) : ℝ :=
  θ⁻¹ ^ 5 * potentialDifferenceEighthMomentBound n Y D β θ L +
    θ⁻¹ * potentialDifferenceGradientFourthBound n Y D β θ L +
      2 * (potentialDifferenceHeatSquareBound n Y D β θ L + (n : ℝ))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original two-pole selfsimilarity, Nash anchors and transport produce
all three components of the actual large test budget on the longer band.
The smallness threshold is the Hessian threshold at error one. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_large_budget_on_long_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ Y D β θ L w : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (hθ : 0 < θ) (hlength : θ ≤ L) (horder : T ≤ U)
    (hsmall : δ ≤ potentialDifferenceHessianThreshold (Module.finrank ℝ E) Y D β θ L 1)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hsep : |T - U| ≤ β⁻¹) (hw : w ∈ Icc (T - β⁻¹) T) :
    let hδcap := hsmall.trans
      (potentialDifferenceHessianThreshold_spec (Module.finrank ℝ E) Y D L hβ hθ
        (by norm_num : (0 : ℝ) < 1)).2.1
    let hδtransfer := hδcap.trans (min_le_left _ _)
    let hδtr := hδtransfer.trans (min_le_left _ _)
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
    (∫ t in (T - L)..(T - θ), ∫ x,
      (T - t)⁻¹ ^ 5 * u t x ^ 8 + (T - t)⁻¹ * (normGradSqFun (g t) (u t) x) ^ 2 +
      deriv (fun z => u z x) t ^ 2 ∂conjugateKernelMeasure g K T p t) ≤
        potentialDifferenceLargeBudgetBound (Module.finrank ℝ E) Y D β θ L := by
  dsimp only
  intro hD
  let n := Module.finrank ℝ E
  let η := twoPoleInnerBand θ L β⁻¹
  let u := kernelPotentialDifference S.base.metric K T U 1 p q
  have hs := potentialDifferenceHessianThreshold_spec n Y D L hβ hθ
    (by norm_num : (0 : ℝ) < 1)
  have hδtransfer : δ ≤ potentialDifferenceTransferThreshold n Y D β θ L :=
    (hsmall.trans hs.2.1).trans (min_le_left _ _)
  have hH := h.kernelPotentialDifference_hessian_small_on_long_band hsecond hS hK hg
    hflow hcarrier ha hTb hUb hβ hθ (by norm_num : (0 : ℝ) < 1) hlength horder
    hsmall hanchor hanchorU hsep hw hD
  have hR := h.kernelPotentialDifference_heat_sq_on_long_band hsecond hS hK hg
    hflow hcarrier ha hTb hUb hβ hθ hlength horder hδtransfer hanchor hanchorU hsep hw hD
  have hG := h.kernelPotentialDifference_gradient_four_on_long_band hsecond hS hK hg
    hflow hcarrier ha hTb hUb hβ hθ hlength horder hδtransfer hanchor hanchorU hsep hw hD
  have hU := h.kernelPotentialDifference_eighth_moment_on_long_band hsecond hS hK hg
    hflow hcarrier ha hTb hUb hβ hθ hlength horder hδtransfer hanchor hanchorU hsep hw hD
  have hη := twoPoleInnerBand_spec hθ L β⁻¹
  have hδη : δ ≤ η / 2 := hδtransfer.trans (min_le_right _ _)
  have hδε : δ ≤ η := hδη.trans (by linarith only [hη.1.1])
  have hgap : U - T ≤ β⁻¹ := by linarith only [(abs_le.mp hsep).1]
  have hband := (two_pole_long_band_subset_inner_bands (L := L) hθ horder hgap).1
  have hsd : T - L ≤ T - θ := sub_le_sub_left hlength T
  have hdT : T - θ < T := sub_lt_self T hθ
  have hdU : T - θ < U := hdT.trans_le horder
  have haη : a ≤ splittingStart T η 1 :=
    ha.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ h.epsilon_pos hδε) (sq_nonneg (1 : ℝ))) T)
  have has : a ≤ T - L := haη.trans (hband (left_mem_Icc.mpr hsd)).1
  have hbandcarrier : Icc (T - L) (T - θ) ⊆ J.carrier := fun t ht =>
    hcarrier ⟨has.trans ht.1, (ht.2.trans hdT.le).trans hTb⟩
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc (T - L) (T - θ) ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn hK hTb hUb 1 p q).mono
      (prod_mono (fun t ht => ⟨has.trans ht.1,
        lt_min (ht.2.trans_lt hdT) (ht.2.trans_lt hdU)⟩) Subset.rfl)
  have hD2 := time_deriv_sq_integrable_and_le_of_heat_residual S hS hK hg has hsd hdT hTb
    hbandcarrier p u hu hH.2 hR.2
  simp only [SolutionOn.family_metric, mul_one] at hD2
  have hb := test_large_budget_le_of_moments hK hg has hsd hdT hTb p u hu hU.2 hG.2 hD2.2
  simpa only [sub_sub_cancel, potentialDifferenceLargeBudgetBound] using hb

end RicciFlow.Bamler.Structure

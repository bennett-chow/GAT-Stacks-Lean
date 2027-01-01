/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceHessianSmall
import RicciFlow.Bamler.Structure.PotentialDifferenceSmallBudgetParameters
import RicciFlow.Bamler.Structure.PotentialDifferenceHeatError
import RicciFlow.Geometry.Flow.RicciFlow.TestSmallBudgetFromResidual

/-! # The original small test budget for the actual potential difference -/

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

/-- The original two-pole hypotheses make the actual combined small test
budget arbitrarily small. The test function and all residual, Hessian,
measure-transfer and integrability inputs are produced by the proof. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_small_budget_on_long_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ Y D β θ L w ζ : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (hθ : 0 < θ) (hζ : 0 < ζ) (hlength : θ ≤ L) (horder : T ≤ U)
    (hsmall : δ ≤ potentialDifferenceSmallBudgetThreshold (Module.finrank ℝ E) Y D β θ L ζ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hsep : |T - U| ≤ β⁻¹) (hw : w ∈ Icc (T - β⁻¹) T) :
    let hρ := (potentialDifferenceSmallBudgetErrorTolerance_spec
      (Module.finrank ℝ E) θ L hζ).1
    let hδcap := hsmall.trans
      (potentialDifferenceSmallBudgetThreshold_spec (Module.finrank ℝ E) Y D L hβ hθ hζ).2.1
    let hδH := hδcap.trans (min_le_right _ _)
    let hδtransfer := (hδH.trans
      (potentialDifferenceHessianThreshold_spec (Module.finrank ℝ E) Y D L hβ hθ hρ).2.1).trans
        (min_le_left _ _)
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
      (Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| +
        normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
          ∂conjugateKernelMeasure g K T p t) ≤ ζ := by
  dsimp only
  intro hD
  let n := Module.finrank ℝ E
  let ρ := potentialDifferenceSmallBudgetErrorTolerance n θ L ζ
  let η := twoPoleInnerBand θ L β⁻¹
  let u := kernelPotentialDifference S.base.metric K T U 1 p q
  have hρ := potentialDifferenceSmallBudgetErrorTolerance_spec n θ L hζ
  have hs := potentialDifferenceSmallBudgetThreshold_spec n Y D L hβ hθ hζ
  have hδcap := hsmall.trans hs.2.1
  have hδH : δ ≤ potentialDifferenceHessianThreshold n Y D β θ L ρ :=
    hδcap.trans (min_le_right _ _)
  have hδtransfer : δ ≤ potentialDifferenceTransferThreshold n Y D β θ L :=
    (hδH.trans (potentialDifferenceHessianThreshold_spec n Y D L hβ hθ hρ.1).2.1).trans
      (min_le_left _ _)
  have hH := h.kernelPotentialDifference_hessian_small_on_long_band hsecond hS hK hg
    hflow hcarrier ha hTb hUb hβ hθ hρ.1 hlength horder hδH hanchor hanchorU hsep hw hD
  have hR := h.kernelPotentialDifference_heat_error_on_long_band hsecond hS hK hg
    hflow hcarrier ha hTb hUb hβ hθ hlength horder hδtransfer hanchor hanchorU hsep hw hD
  have hRbound := hR.2.trans (hs.2.2 δ ⟨h.epsilon_pos, hsmall⟩)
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
  have hb := test_small_budget_le_of_heat_residual S hS hK hg has hsd hdT hTb
    hbandcarrier p u hu hH.2 hRbound
  have hlen : (T - θ) - (T - L) = L - θ := by ring
  simp only [SolutionOn.family_metric, sub_sub_cancel, hlen] at hb
  exact hb.trans hρ.2

end RicciFlow.Bamler.Structure

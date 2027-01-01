/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceLargeBudget
import RicciFlow.Analysis.Heat.Evolving.TestLargeBudgetComponents

/-! # Reference-band gradient energy from a common-time transport bound -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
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

/-- Common-time transport anywhere in the allowed initial band gives a
uniform gradient-energy bound on [T-2,T-1]. In particular beta=1/2 permits
the comparison time T-2 without changing either selfsimilarity radius or
Nash-entropy anchor. The bound is independent of the requested later
splitting tolerance, scale and number of poles. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_gradient_energy_of_common_transport
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ Y D β w : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (horder : T ≤ U)
    (hsmall : δ ≤ potentialDifferenceHessianThreshold (Module.finrank ℝ E) Y D β 1 2 1)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hsep : |T - U| ≤ β⁻¹) (hw : w ∈ Icc (T - β⁻¹) T) :
    let hδcap := hsmall.trans
      (potentialDifferenceHessianThreshold_spec (Module.finrank ℝ E) Y D 2 hβ
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)).2.1
    let hδtransfer := hδcap.trans (min_le_left _ _)
    let hδtr := hδtransfer.trans (min_le_left _ _)
    let hδβ := (hδtr.trans (min_le_left _ _)).trans
      (crossPoleTransferThreshold_pos_le (Module.finrank ℝ E) (Y + 1) D hβ
        (by norm_num : (0 : ℝ) < 1)).2.1
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
      (by simpa only [one_pow, mul_one] using hsep)
      (by simpa only [min_eq_left horder, one_pow, mul_one] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 hUb q)).toReal ≤ D →
    let g := S.base.metric
    let u := kernelPotentialDifference g K T U 1 p q
    let F := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂conjugateKernelMeasure g K T p t
    IntegrableOn F (Icc (T - 2) (T - 1)) ∧
      (∫ t in (T - 2)..(T - 1), F t) ≤
        1 + 2 * potentialDifferenceLargeBudgetBound (Module.finrank ℝ E) Y D β 1 2 := by
  dsimp only
  intro hD
  let n := Module.finrank ℝ E
  let u := kernelPotentialDifference S.base.metric K T U 1 p q
  have hb := h.kernelPotentialDifference_large_budget_on_long_band hsecond hS hK hg
    hflow hcarrier ha hTb hUb hβ (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) ≤ 2) horder hsmall hanchor hanchorU hsep hw hD
  let η := twoPoleInnerBand 1 2 β⁻¹
  have hη := twoPoleInnerBand_spec (by norm_num : (0 : ℝ) < 1) 2 β⁻¹
  have hcap := hsmall.trans
    (potentialDifferenceHessianThreshold_spec n Y D 2 hβ
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)).2.1
  have hδη : δ ≤ η / 2 := (hcap.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδε : δ ≤ η := hδη.trans (by linarith only [hη.1.1])
  have hgap : U - T ≤ β⁻¹ := by linarith only [(abs_le.mp hsep).1]
  have hband := (two_pole_long_band_subset_inner_bands
    (L := 2) (by norm_num : (0 : ℝ) < 1) horder hgap).1
  have haη : a ≤ splittingStart T η 1 :=
    ha.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ h.epsilon_pos hδε) (sq_nonneg (1 : ℝ))) T)
  have has : a ≤ T - 2 := haη.trans (hband (by constructor <;> linarith)).1
  have hsd : T - 2 ≤ T - 1 := by linarith
  have hdT : T - 1 < T := by linarith
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc (T - 2) (T - 1) ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn hK hTb hUb 1 p q).mono
      (prod_mono (fun t ht => ⟨has.trans ht.1,
        lt_min (ht.2.trans_lt hdT) ((ht.2.trans_lt hdT).trans_le horder)⟩) Subset.rfl)
  have hG := (test_large_budget_components hK hg has hsd hdT hTb p u hu hb).2.1
  have henergy := integral_gradient_sq_le_of_weighted_fourth_moment hK hg has hsd hdT hTb
    u hu p hG
  have htime : Icc (T - 2) (T - 1) ⊆ Icc a T :=
    fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hqc := gradient_norm_sq_continuousOn_family S.base.metric hmetric u hu
  have hi := (hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdT)) hTb p htime
    (fun t x => normGradSqFun (S.base.metric t) (u t) x) hqc).integrableOn_Icc (μ := volume)
  refine ⟨hi, ?_⟩
  have hlen : (T - 1) - (T - 2) = (1 : ℝ) := by ring
  simpa only [hlen, sub_sub_cancel] using henergy

end RicciFlow.Bamler.Structure

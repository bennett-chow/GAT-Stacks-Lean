/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceSourceLargeBudget
import RicciFlow.Analysis.Heat.Evolving.TestLargeBudgetComponents

/-! # Uniform gradient energy on the fixed reference band -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- The reference-band gradient energy depends only on n,Y,D. -/
def potentialDifferenceBaseGradientEnergyBound (n : ℕ) (Y D : ℝ) : ℝ :=
  1 + 2 * potentialDifferenceLargeBudgetBound n Y (2 * D) 1 1 2

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original source data yield the fixed-band bound in `Cl_nab_ui_L2_bound`.
The numerical bound and sufficient threshold are independent of the later
splitting scale, the target error and the number of poles. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_gradient_energy_on_base_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ Y D : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (horder : T ≤ U)
    (hsmall : δ ≤ potentialDifferenceSourceLargeBudgetThreshold (Module.finrank ℝ E) Y D 1 2)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hsep : |T - U| ≤ 1) :
    let hav : a ≤ T - 10 := by
      have hδ10 : δ ≤ 1 / 10 := hsmall.trans (min_le_left _ _)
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
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans horder) hUb q)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    let g := S.base.metric
    let u := kernelPotentialDifference g K T U 1 p q
    let F := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂conjugateKernelMeasure g K T p t
    IntegrableOn F (Icc (T - 2) (T - 1)) ∧
      (∫ t in (T - 2)..(T - 1), F t) ≤
        potentialDifferenceBaseGradientEnergyBound (Module.finrank ℝ E) Y D := by
  dsimp only
  intro hD0 hD1
  let u := kernelPotentialDifference S.base.metric K T U 1 p q
  have hb := h.kernelPotentialDifference_large_budget_of_source_transport hsecond hS hK hg
    hflow hcarrier ha hTb hUb (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
    horder hsmall hanchor hanchorU hsep hD0 hD1
  have hδ10 : δ ≤ 1 / 10 := hsmall.trans (min_le_left _ _)
  have hinv := inv_anti₀ h.epsilon_pos hδ10
  norm_num at hinv
  have ha' : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
  have has : a ≤ T - 2 := by linarith only [ha', hinv]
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
  simpa only [hlen, sub_sub_cancel, potentialDifferenceBaseGradientEnergyBound] using henergy

end RicciFlow.Bamler.Structure

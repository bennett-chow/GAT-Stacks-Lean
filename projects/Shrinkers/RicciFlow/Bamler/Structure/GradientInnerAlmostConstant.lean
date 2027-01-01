/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GradientAlmostConstantContinuousConstruction
import RicciFlow.Bamler.Structure.GradientInnerAlmostConstantParameters
import RicciFlow.Geometry.Flow.RicciFlow.TestSmallBudgetAddSub
import RicciFlow.Analysis.Heat.Evolving.TestLargeBudgetAddSub
import RicciFlow.Analysis.Heat.Evolving.GradientPolarization

/-! # Almost constancy of inner products from individual test budgets

This proves the scalar-lemma application in Bamler III `Cl_nabzizj_qij`
for arbitrary smooth test functions with the two individual source budgets.
Producing these budgets for the source's geometric functions remains a
separate dependency.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Individual small and higher-moment test budgets produce a single
constant for the actual gradient inner product. Both weighted and ordinary
space-time errors are controlled, on the original closed band. The threshold
is fixed before the flow, radius, interval and test functions. -/
theorem IsAlmostSelfsimilar.gradient_inner_almost_constant
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d Y A δstar : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : 0 < ε) (hδstar : 0 < δstar)
    (hsmall : δ ≤ gradientInnerAlmostConstantThreshold (Module.finrank ℝ E) Y ε A δstar)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
    let B := fun w : ℝ → M → ℝ => ∫ t in s..d, ∫ x,
      (Real.sqrt (T - t))⁻¹ * |deriv (fun r => w r x) t| +
      normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (w t) x) ∂ν t
    let C := fun w : ℝ → M → ℝ => ∫ t in s..d, ∫ x,
      (T - t)⁻¹ ^ 5 * w t x ^ 8 +
      (T - t)⁻¹ * (normGradSqFun (S.family.metric t) (w t) x) ^ 2 +
      deriv (fun r => w r x) t ^ 2 ∂ν t
    B u ≤ δ → B v ≤ δ → C u ≤ A → C v ≤ A →
    ∃ q₀ : ℝ,
      let F := fun t x => |(S.family.metric t).inner x
        (gradFun (S.family.metric t) (u t) x) (gradFun (S.family.metric t) (v t) x) - q₀|
      IntegrableOn (fun t => ∫ x, (T - t)⁻¹ * F t x ∂ν t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, (T - t)⁻¹ * F t x ∂ν t) ≤ δstar ∧
      IntegrableOn (fun t => ∫ x, F t x ∂ν t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, F t x ∂ν t) ≤ ε⁻¹ * r ^ 2 * δstar := by
  dsimp only
  intro hδu hδv hAu hAv
  have hcap : δ ≤ (1 : ℝ) / 8 := hsmall.trans (min_le_left _ _)
  have hth : 4 * δ ≤
      continuousGradientAlmostConstantThreshold (Module.finrank ℝ E) Y ε (256 * A)
        (2 * δstar) := by
    have hle := hsmall.trans (min_le_right _ _)
    linarith only [hle]
  have hδε : δ ≤ ε := by
    have htε : continuousGradientAlmostConstantThreshold (Module.finrank ℝ E) Y ε
        (256 * A) (2 * δstar) ≤ ε / 2 := min_le_left _ _
    linarith only [hth, htε, h.epsilon_pos]
  have hδ4 : δ ≤ 4 * δ := by linarith only [h.epsilon_pos]
  have h4 := h.mono hδ4 (by linarith only [hcap])
  have hstart4 : splittingStart T δ r ≤ splittingStart T (4 * δ) r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδ4)
      (sq_nonneg r)) T
  have hstartε : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have has : a ≤ s := (ha.trans hstartε).trans (hband (left_mem_Icc.mpr hsd)).1
  have hdT : d < T := by
    have hd := (hband (right_mem_Icc.mpr hsd)).2
    have hpos := mul_pos hε (sq_pos_of_pos h.radius_pos)
    dsimp only [splittingEnd] at hd
    linarith only [hd, hpos]
  have hcarrier' : Icc s d ⊆ J.carrier :=
    (Icc_subset_Icc has hdT.le).trans hcarrier
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let B := fun w : ℝ → M → ℝ => ∫ t in s..d, ∫ x,
    (Real.sqrt (T - t))⁻¹ * |deriv (fun r => w r x) t| +
    normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (w t) x) ∂ν t
  let C := fun w : ℝ → M → ℝ => ∫ t in s..d, ∫ x,
    (T - t)⁻¹ ^ 5 * w t x ^ 8 +
    (T - t)⁻¹ * (normGradSqFun (S.family.metric t) (w t) x) ^ 2 +
    deriv (fun r => w r x) t ^ 2 ∂ν t
  have hs : B (fun t x => u t x + v t x) ≤ 2 * (B u + B v) ∧
      B (fun t x => u t x - v t x) ≤ 2 * (B u + B v) :=
    test_small_budget_add_sub_le S hS hK hg has hsd hdT hTb hcarrier' p u v hu hv
  have hl : C (fun t x => u t x + v t x) ≤ 128 * (C u + C v) ∧
      C (fun t x => u t x - v t x) ≤ 128 * (C u + C v) :=
    test_large_budget_add_sub_le hK hg has hsd hdT hTb p u v hu hv
  change B u ≤ δ at hδu
  change B v ≤ δ at hδv
  change C u ≤ A at hAu
  change C v ≤ A at hAv
  have hs' : 2 * (B u + B v) ≤ 4 * δ := by linarith only [hδu, hδv]
  have hl' : 128 * (C u + C v) ≤ 256 * A := by linarith only [hAu, hAv]
  have hδstar' : 0 < 2 * δstar := mul_pos (by norm_num) hδstar
  obtain ⟨cPlus, _, hp⟩ := h4.gradient_almost_constant hS hK hg (ha.trans hstart4)
    hTb hflow hcarrier hε hδstar' hth hanchor hsd hband (fun t x => u t x + v t x)
    (hu.add hv) (hs.1.trans hs') (hl.1.trans hl')
  obtain ⟨cMinus, _, hm⟩ := h4.gradient_almost_constant hS hK hg (ha.trans hstart4)
    hTb hflow hcarrier hε hδstar' hth hanchor hsd hband (fun t x => u t x - v t x)
    (hu.sub hv) (hs.2.trans hs') (hl.2.trans hl')
  have hw := weighted_gradient_inner_fluctuation_integrable_and_le_of_sum_sub
    hK hg has hsd hdT hTb p u v hu hv cPlus cMinus hp hm
  have ho := gradient_inner_fluctuation_integrable_and_le_of_weighted_sum_sub
    hK hg has hsd hdT hTb p u v hu hv cPlus cMinus hp hm
  have he : (2 * δstar + 2 * δstar) / 4 = δstar := by ring
  rw [he] at hw ho
  refine ⟨(cPlus - cMinus) / 4, hw.1, hw.2, ho.1, ho.2.trans ?_⟩
  have htime : T - s ≤ ε⁻¹ * r ^ 2 := by
    have hsε := (hband (left_mem_Icc.mpr hsd)).1
    dsimp only [splittingStart] at hsε
    linarith only [hsε]
  exact mul_le_mul_of_nonneg_right htime hδstar.le

end RicciFlow.Bamler.Structure

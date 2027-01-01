/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarPotentialMoments
import RicciFlow.Analysis.Heat.Evolving.WeightedFluctuation
import RicciFlow.Geometry.Flow.RicciFlow.GradientFluctuation
import RicciFlow.Analysis.Calculus.BackwardTimeWeight

/-! # Small integrated potential-weighted gradient fluctuation

This closes the integrated form of Bamler III `eq_intint_bounds_5`, using
the original Nash anchor and the Hessian and weighted gradient budgets.
No uniform slice-wise fourth-moment bound is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- A uniform modulus for the time-integrated potential-weighted fluctuation. -/
def gradientPotentialFluctuationBound (n : ℕ) (Y L A δ : ℝ) : ℝ :=
  Real.sqrt (4 * Real.sqrt (2 * L) * Real.sqrt δ * Real.sqrt (L * (1 + A))) *
    Real.sqrt ((L * A + L * selfsimilarPotentialMomentBound n Y 4) / 2)

theorem tendsto_gradientPotentialFluctuationBound_zero (n : ℕ) (Y L A : ℝ) :
    Tendsto (gradientPotentialFluctuationBound n Y L A) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (gradientPotentialFluctuationBound n Y L A) :=
    ((continuous_const.mul Real.continuous_sqrt).mul continuous_const).sqrt.mul continuous_const
  simpa only [gradientPotentialFluctuationBound, Real.sqrt_zero, mul_zero, zero_mul] using
    hc.tendsto 0

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The Hessian and time-weighted fourth-gradient budgets give a small
integrated potential-weighted fluctuation, uniformly over every closed
subinterval of the selfsimilarity target band, at any radius. -/
theorem IsAlmostSelfsimilar.gradient_potential_fluctuation_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d Y A : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hH : (∫ t in s..d, ∫ x, normSq0S (S.family.metric t) x 2
      (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ * (normGradSqFun (S.family.metric t) (u t) x) ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
    let q := fun t => normGradSqFun (S.family.metric t) (u t)
    let F := fun t => ∫ x, |q t x - ∫ y, q t y ∂ν t| *
      |kernelPotential S.family.metric K t T p x - ((Module.finrank ℝ E : ℝ) / 2 + W)| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤
        gradientPotentialFluctuationBound (Module.finrank ℝ E) Y (ε⁻¹ * r ^ 2) A δ := by
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let q := fun t => normGradSqFun (S.family.metric t) (u t)
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let w := fun t x => kernelPotential S.family.metric K t T p x -
    ((Module.finrank ℝ E : ℝ) / 2 + W)
  let L := ε⁻¹ * r ^ 2
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hs := (hband (left_mem_Icc.mpr hsd)).1
  have has := ha.trans (hstart.trans hs)
  have hdT := (hband (right_mem_Icc.mpr hsd)).2.trans_lt
    (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have hL : T - s ≤ L := by dsimp only [splittingStart] at hs; linarith only [hs]
  have hL0 : 0 ≤ L := (sub_nonneg.mpr (hsd.trans hdT.le)).trans hL
  have hlen : d - s ≤ L := (sub_le_sub_right hdT.le s).trans hL
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hqc : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family S.family.metric hmetric u hu
  have hwc : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    ((kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)).sub continuousOn_const
  obtain ⟨hi, hb⟩ := weighted_fluctuation_time_integrable_and_le hK hg has hsd hdT hTb
    p q w hqc hwc
  have hF := gradient_sq_fluctuation_time_le_of_fourth_moment S hS hflow hg hK
    has hsd hdT hTb (htime.trans hcarrier) p u hu hL hH hA
  have hQ₂c : ContinuousOn (fun t => ∫ x, q t x ^ 2 ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT)) hTb p
      htime (fun t x => q t x ^ 2) (hqc.pow 2)
  have hQ₂i : IntervalIntegrable (fun t => ∫ x, q t x ^ 2 ∂ν t) volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hQ₂c)
  have hQ₂ : (∫ t in s..d, ∫ x, q t x ^ 2 ∂ν t) ≤ L * A := by
    have hh := intervalIntegral.integral_le_pow_mul_inv_pow_weight hsd hdT hL hQ₂i
      (fun t _ => integral_nonneg (fun x => sq_nonneg _)) 1
    simp only [pow_one] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hL0
    simpa only [integral_const_mul] using hA
  have hW₄ : (∫ t in s..d, ∫ x, w t x ^ 4 ∂ν t) ≤
      L * selfsimilarPotentialMomentBound (Module.finrank ℝ E) Y 4 := by
    have hh := (h.potential_moment_time_integrable_and_le hS hK hg ha hTb hflow hcarrier
      hε hsmall hanchor hsd hband 4).2
    simp only [(by decide : Even (4 : ℕ)).pow_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hlen
      (selfsimilarPotentialMomentBound_nonneg _ _ _))
  refine ⟨hi, hb.trans ?_⟩
  unfold gradientPotentialFluctuationBound
  apply mul_le_mul (Real.sqrt_le_sqrt hF)
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (add_le_add hQ₂ hW₄) (by norm_num)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end RicciFlow.Bamler.Structure

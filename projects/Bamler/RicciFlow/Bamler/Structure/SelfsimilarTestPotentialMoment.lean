/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarPotentialMoments
import RicciFlow.Analysis.Heat.Evolving.HomogeneousMoments
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # The mixed test-potential fourth moment at arbitrary radius -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weighted eighth test moment and the actual centered potential
eighth moment control their mixed fourth moment. Its radius-sixth-power
factor follows without a rescaled flow or a slice-wise test budget. -/
theorem IsAlmostSelfsimilar.test_potential_fourth_moment_integrable_and_le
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
    (u : ℝ → M → ℝ) (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ))
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * u t x ^ 8
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let z := fun t x => kernelPotential S.family.metric K t T p x -
      ((Module.finrank ℝ E : ℝ) / 2 + W)
    let F := fun t => ∫ x, (u t x * z t x) ^ 4
      ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ r ^ 6 *
        (Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) *
          Real.sqrt (ε⁻¹ * selfsimilarPotentialMomentBound (Module.finrank ℝ E) Y 8)) := by
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let z := fun t x => kernelPotential S.family.metric K t T p x -
    ((Module.finrank ℝ E : ℝ) / 2 + W)
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hs := (hband (left_mem_Icc.mpr hsd)).1
  have has := ha.trans (hstart.trans hs)
  have hdT := (hband (right_mem_Icc.mpr hsd)).2.trans_lt
    (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have hL : T - s ≤ ε⁻¹ * r ^ 2 := by
    dsimp only [splittingStart] at hs
    linarith only [hs]
  have hlen : d - s ≤ ε⁻¹ * r ^ 2 := (sub_le_sub_right hdT.le s).trans hL
  have hzc : ContinuousOn (Function.uncurry z) (Icc s d ×ˢ univ) :=
    ((kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)).sub continuousOn_const
  have hu4 : ContinuousOn (Function.uncurry (fun t x => u t x ^ 4)) (Icc s d ×ˢ univ) := by
    intro q hq
    exact (hu q hq).pow 4
  have hz4 : ContinuousOn (Function.uncurry (fun t x => z t x ^ 4)) (Icc s d ×ˢ univ) := by
    intro q hq
    exact (hzc q hq).pow 4
  obtain ⟨hi, hb⟩ := abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd hdT hTb
    p (fun t x => u t x ^ 4) (fun t x => z t x ^ 4) hu4 hz4
  simp only [← mul_pow, abs_pow, (by decide : Even (4 : ℕ)).pow_abs] at hi hb
  simp only [← pow_mul, show 4 * 2 = 8 by decide] at hb
  have hU := integral_abs_pow_le_of_homogeneous_weighted_moment hK hg has hsd hdT hTb p u hu
    8 8 5 le_rfl (by decide) hL h.radius_pos
    (by simpa only [(by decide : Even (8 : ℕ)).pow_abs] using hA)
  simp only [(by decide : Even (8 : ℕ)).pow_abs] at hU
  have hZ : (∫ t in s..d, ∫ x, z t x ^ 8 ∂ν t) ≤ r ^ 2 *
      (ε⁻¹ * selfsimilarPotentialMomentBound (Module.finrank ℝ E) Y 8) := by
    have hh := (h.potential_moment_time_integrable_and_le hS hK hg ha hTb hflow hcarrier
      hε hsmall hanchor hsd hband 8).2
    simp only [(by decide : Even (8 : ℕ)).pow_abs] at hh
    apply (hh.trans (mul_le_mul_of_nonneg_right hlen
      (selfsimilarPotentialMomentBound_nonneg _ _ _))).trans_eq
    ring
  refine ⟨hi, hb.trans ?_⟩
  have hh := mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hZ)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply hh.trans_eq
  rw [Real.sqrt_mul (pow_nonneg h.radius_pos.le 10),
    show r ^ (8 + 2) = (r ^ 5) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg h.radius_pos.le 5), Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq h.radius_pos.le]
  ring

end RicciFlow.Bamler.Structure

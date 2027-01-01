/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarBracketEnergy
import RicciFlow.Bamler.Structure.SelfsimilarBracketError
import RicciFlow.Analysis.Heat.Evolving.WeightedFluctuation
import RicciFlow.Analysis.Calculus.BackwardTimeWeight

/-! # The test-square weighted bracket error at arbitrary radius

This supplies Bamler III `eq_intint_bounds_2` from original geometric
hypotheses and the weighted eighth test-function moment.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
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

/-- The actual centered bracket times the test square has an integrable
radius-fourth-power bound with a dimensionless vanishing factor. -/
theorem IsAlmostSelfsimilar.sq_mul_abs_bracket_integrable_and_le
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
    let F := fun t => ∫ x, u t x ^ 2 *
      |perelmanDifferentialBracket (S.family.metric t) (T - t)
        (kernelPotential S.family.metric K t T p) x - W|
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ r ^ 4 *
        (Real.sqrt (ε⁻¹ * δ) * Real.sqrt
          ((selfsimilarBracketSecondMomentBound (Module.finrank ℝ E) Y ε + ε⁻¹ ^ 5 * A) / 2)) := by
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let q := fun t x => perelmanDifferentialBracket (S.family.metric t) (T - t)
    (kernelPotential S.family.metric K t T p) x - W
  let w := fun t x => u t x ^ 2 / r ^ 2
  let U := fun t => ∫ x, u t x ^ 8 ∂ν t
  let G := fun t => ∫ x, |q t x| * |w t x| ∂ν t
  let F := fun t => ∫ x, u t x ^ 2 * |q t x| ∂ν t
  let D := selfsimilarBracketSecondMomentBound (Module.finrank ℝ E) Y ε
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hs := hband (left_mem_Icc.mpr hsd)
  have hd := hband (right_mem_Icc.mpr hsd)
  have has := (ha.trans hstart).trans hs.1
  have hdT := hd.2.trans_lt (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hL : T - s ≤ ε⁻¹ * r ^ 2 := by
    have hh := hs.1
    dsimp only [splittingStart] at hh
    linarith only [hh]
  have hqc : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ) := by
    intro z hz
    exact ((kernelPotential_bracket_contMDiffOn_closed_band hK hg has hdT hTb p).continuousOn
      z hz).sub continuousWithinAt_const
  have hwc : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) := by
    intro z hz
    exact ((hu z hz).pow 2).div_const (r ^ 2)
  have hUc : ContinuousOn U (Icc s d) := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdT)) hTb p htime (fun t x => u t x ^ 8)
    (by intro z hz; exact (hu z hz).pow 8)
  have hUi : IntervalIntegrable U volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hUc)
  have hU : (∫ t in s..d, U t) ≤ (ε⁻¹ * r ^ 2) ^ 5 * A := by
    have hb := intervalIntegral.integral_le_pow_mul_inv_pow_weight hsd hdT hL hUi
      (fun t _ => integral_nonneg (fun x => by positivity)) 5
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _
      (pow_nonneg (mul_nonneg (inv_nonneg.mpr hε.1.le) (sq_nonneg r)) 5)
    simpa only [integral_const_mul] using hA
  have hw4 (t : ℝ) (x : M) : w t x ^ 4 = (r ^ 8)⁻¹ * u t x ^ 8 := by
    dsimp only [w]
    rw [div_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv]
    ring
  have hW : (∫ t in s..d, ∫ x, w t x ^ 4 ∂ν t) ≤ r ^ 2 * (ε⁻¹ ^ 5 * A) := by
    simp_rw [hw4, integral_const_mul]
    rw [intervalIntegral.integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr (pow_nonneg h.radius_pos.le 8))).trans_eq
    calc
      _ = (r ^ 8)⁻¹ * (r ^ 8 * (r ^ 2 * (ε⁻¹ ^ 5 * A))) := by congr 1; ring
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 8 h.radius_pos.ne'), one_mul]
  have hQ₁ := (h.abs_bracket_integrable_and_le_on hK hg ha hTb hδε hε.2 hsd hband).2
  have hQ₂ := (h.bracket_sq_integrable_and_le_on hS hK hg ha hTb
    hflow hcarrier hε hsmall hanchor hsd hband).2
  obtain ⟨hi, hb⟩ := moment_product_time_integrable_and_le hK hg has hsd hdT hTb p q w hqc hwc
  have hbound : (∫ t in s..d, G t) ≤ r ^ 2 *
      (Real.sqrt (ε⁻¹ * δ) * Real.sqrt ((D + ε⁻¹ ^ 5 * A) / 2)) := by
    apply hb.trans
    have hh := mul_le_mul (Real.sqrt_le_sqrt hQ₁)
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (add_le_add hQ₂ hW)
        (by norm_num : (0 : ℝ) ≤ 2))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply hh.trans_eq
    rw [show (ε⁻¹ * r ^ 2) * δ = r ^ 2 * (ε⁻¹ * δ) by ring,
      show (r ^ 2 * D + r ^ 2 * (ε⁻¹ ^ 5 * A)) / 2 =
        r ^ 2 * ((D + ε⁻¹ ^ 5 * A) / 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq h.radius_pos.le]
    ring
  have heq (t : ℝ) : F t = r ^ 2 * G t := by
    change (∫ x, u t x ^ 2 * |q t x| ∂ν t) = r ^ 2 * ∫ x, |q t x| * |w t x| ∂ν t
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [w]
    simp only [abs_div, abs_sq]
    rw [mul_comm (r ^ 2), mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 h.radius_pos.ne')]
    ring
  refine ⟨(hi.const_mul (r ^ 2)).congr (Eventually.of_forall (fun t => (heq t).symm)), ?_⟩
  change (∫ t in s..d, F t) ≤ _
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul]
  convert mul_le_mul_of_nonneg_left hbound (sq_nonneg r) using 1
  ring

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WithinDerivativeIntegral
import RicciFlow.Analysis.Heat.Evolving.MomentComparison
import RicciFlow.Analysis.Heat.Evolving.GradientMoment
import RicciFlow.Geometry.Operator.Gradient.AddBounds

/-! # Higher-moment test budgets for sums and differences -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Either a sum or a difference has combined higher-moment budget at most
128 times the sum of the original budgets. This includes the eighth scalar
moment, fourth gradient moment and ordinary time-derivative square. -/
theorem test_large_budget_add_sub_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ)) :
    let B := fun w : ℝ → M → ℝ => ∫ t in s..d, ∫ x,
      (T - t)⁻¹ ^ 5 * w t x ^ 8 + (T - t)⁻¹ * (normGradSqFun (g t) (w t) x) ^ 2 +
      deriv (fun r => w r x) t ^ 2 ∂conjugateKernelMeasure g K T p t
    B (fun t x => u t x + v t x) ≤ 128 * (B u + B v) ∧
      B (fun t x => u t x - v t x) ≤ 128 * (B u + B v) := by
  dsimp only
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same, add_zero, mul_zero, le_refl, and_self]
  let ν := fun t => conjugateKernelMeasure g K T p t
  let D := fun (w : ℝ → M → ℝ) t x => derivWithin (fun r => w r x) (Icc s d) t
  let Q := fun (w : ℝ → M → ℝ) t x => normGradSqFun (g t) (w t) x
  let F := fun (w : ℝ → M → ℝ) t x =>
    (T - t)⁻¹ ^ 5 * w t x ^ 8 + (T - t)⁻¹ * Q w t x ^ 2 + D w t x ^ 2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hc (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ)) :
      ContinuousOn (Function.uncurry (F w)) (Icc s d ×ˢ univ) := by
    have hDc : ContinuousOn (Function.uncurry (D w)) (Icc s d ×ˢ univ) :=
      (hw.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn
    have hQc := gradient_norm_sq_continuousOn_family g hmetric w hw
    have hweight : ContinuousOn (fun z : ℝ × M => (T - z.1)⁻¹)
        (Icc s d ×ˢ univ) :=
      (continuousOn_const.sub continuousOn_fst).inv₀
        (fun z hz => ne_of_gt (sub_pos.mpr (hz.1.2.trans_lt hdT)))
    exact (((hweight.pow 5).mul (hw.continuousOn.pow 8)).add
      (hweight.mul (hQc.pow 2))).add (hDc.pow 2)
  have hslice (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (w t) :=
    contMDiffOn_univ.mp (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hdiff (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      DifferentiableWithinAt ℝ (fun r => w r x) (Icc s d) t := by
    have htC : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r => w r x) (Icc s d) :=
      hw.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hr => ⟨hr, mem_univ x⟩)
    exact htC.contDiffOn.differentiableOn (by simp) t ht
  have htransfer (w : ℝ → M → ℝ) :=
    intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν w
      (fun t x y => (T - t)⁻¹ ^ 5 * w t x ^ 8 + (T - t)⁻¹ * Q w t x ^ 2 + y ^ 2)
  have hb (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ))
      (hU : ∀ t ∈ Icc s d, ∀ x, w t x ^ 8 ≤ 128 * (u t x ^ 8 + v t x ^ 8))
      (hQ : ∀ t ∈ Icc s d, ∀ x, Q w t x ^ 2 ≤ 8 * (Q u t x ^ 2 + Q v t x ^ 2))
      (hD : ∀ t ∈ Icc s d, ∀ x, D w t x ^ 2 ≤ 2 * (D u t x ^ 2 + D v t x ^ 2)) :
      (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * w t x ^ 8 +
        (T - t)⁻¹ * Q w t x ^ 2 + deriv (fun r => w r x) t ^ 2 ∂ν t) ≤ 128 *
      ((∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * u t x ^ 8 +
        (T - t)⁻¹ * Q u t x ^ 2 + deriv (fun r => u r x) t ^ 2 ∂ν t) +
       ∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * v t x ^ 8 +
        (T - t)⁻¹ * Q v t x ^ 2 + deriv (fun r => v r x) t ^ 2 ∂ν t) := by
    rw [← htransfer w, ← htransfer u, ← htransfer v]
    apply moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
      (F w) (F u) (F v) (hc w hw) (hc u hu) (hc v hv) 128
    intro t ht x
    have hτ : 0 ≤ (T - t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (ht.2.trans hdT.le))
    have hUb := mul_le_mul_of_nonneg_left (hU t ht x) (pow_nonneg hτ 5)
    have hQb := mul_le_mul_of_nonneg_left (hQ t ht x) hτ
    dsimp only [F]
    nlinarith only [hUb, hQb, hD t ht x,
      mul_nonneg hτ (sq_nonneg (Q u t x)), mul_nonneg hτ (sq_nonneg (Q v t x)),
      sq_nonneg (D u t x), sq_nonneg (D v t x)]
  constructor
  · refine hb (fun t x => u t x + v t x) (hu.add hv) ?_ ?_ ?_
    · intro t ht x
      simpa only [show (2 : ℝ) ^ (8 - 1) = 128 by norm_num] using
        (show Even 8 by decide).add_pow_le (a := u t x) (b := v t x)
    · intro t ht x
      exact normGradSqFun_add_sq_le (g t)
        ((hslice u hu t ht).mdifferentiableAt (by simp))
        ((hslice v hv t ht).mdifferentiableAt (by simp))
    · intro t ht x
      dsimp only [D]
      rw [derivWithin_fun_add (hdiff u hu t ht x) (hdiff v hv t ht x)]
      exact add_sq_le
  · refine hb (fun t x => u t x - v t x) (hu.sub hv) ?_ ?_ ?_
    · intro t ht x
      simpa only [sub_eq_add_neg, neg_pow, Even.neg_one_pow (by decide : Even 8), one_mul,
        show 2 ^ (8 - 1) = (128 : ℝ) by norm_num] using
        (show Even 8 by decide).add_pow_le (a := u t x) (b := -v t x)
    · intro t ht x
      exact normGradSqFun_sub_sq_le (g t)
        ((hslice u hu t ht).mdifferentiableAt (by simp))
        ((hslice v hv t ht).mdifferentiableAt (by simp))
    · intro t ht x
      dsimp only [D]
      rw [derivWithin_fun_sub (hdiff u hu t ht x) (hdiff v hv t ht x)]
      nlinarith only [sq_nonneg (D u t x + D v t x)]

end RicciFlow.Analysis.Heat.Evolving

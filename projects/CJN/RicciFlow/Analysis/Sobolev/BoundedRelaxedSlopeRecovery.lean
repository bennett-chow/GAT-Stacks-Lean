/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeCalculus

/-!
# Uniformly bounded recovery for actual relaxed slopes

Clipping the actual Lipschitz recovery functions to an almost-everywhere bound
preserves scalar convergence and the original strongly convergent slope majorants.
No finite-measure assumption is needed.
-/
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

theorem IsRelaxedSlope.exists_bounded_lipschitz_approximation
    {μ : Measure X} {u G : Lp ℝ 2 μ} (hG : IsRelaxedSlope μ u G)
    {C : ℝ≥0} (hC : ∀ᵐ x ∂μ, |u x| ≤ C) :
    ∃ (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (_ : ∀ n, LipschitzWith (K n) (f n))
      (hf : ∀ n, MemLp (f n) 2 μ) (v : ℕ → Lp ℝ 2 μ),
      (∀ n x, |f n x| ≤ C) ∧
      (∀ n, ∀ᵐ x ∂μ, (asymptoticLipschitz (f n) x).toReal ≤ v n x) ∧
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) ∧
      Tendsto v atTop (𝓝 G) := by
  obtain ⟨f, K, hK, hf, v, hslope, hflim, hvlim⟩ := hG.exists_lipschitz_approximation
  let ψ (t : ℝ) := max (-(C : ℝ)) (min (C : ℝ) t)
  have hψ : LipschitzWith 1 ψ :=
    (LipschitzWith.id.const_min (C : ℝ)).const_max (-(C : ℝ))
  have h0 : ψ 0 = 0 := by
    simp only [ψ, min_eq_right C.coe_nonneg, max_eq_right (neg_nonpos.mpr C.coe_nonneg)]
  have hfix : hψ.compLp h0 u = u := by
    apply Lp.ext
    filter_upwards [hψ.coeFn_compLp h0 u, hC] with x hx hy
    have hc := abs_le.mp hy
    exact hx.trans (by simp only [Function.comp_def, ψ,
      min_eq_right hc.2, max_eq_right hc.1])
  let F (n : ℕ) := (f n).comp ψ hψ
  have hF (n : ℕ) : MemLp (F n) 2 μ := hψ.comp_memLp h0 (hf n)
  refine ⟨F, K, fun n => ?_, hF, v, ?_, ?_, ?_, hvlim⟩
  · change LipschitzWith (K n) (ψ ∘ f n)
    simpa only [one_mul] using hψ.comp (hK n)
  · intro n x
    change |max (-(C : ℝ)) (min (C : ℝ) (f n x))| ≤ C
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [C.coe_nonneg]) (min_le_left _ _)⟩
  · intro n
    filter_upwards [hslope n] with x hx
    have hchain := asymptoticLipschitz_comp_le hψ (f n) x
    simp only [ENNReal.coe_one, one_mul] at hchain
    exact (ENNReal.toReal_mono (asymptoticLipschitz_ne_top (hK n) x) hchain).trans hx
  · have hh := ((hψ.continuous_compLp h0).tendsto u).comp hflim
    rw [hfix] at hh
    have he (n : ℕ) : (hF n).toLp (F n) = hψ.compLp h0 ((hf n).toLp (f n)) :=
      (hψ.compLp_toLp_real h0 (hf n)).symm
    simpa only [he, Function.comp_def] using hh

end MeasureTheory

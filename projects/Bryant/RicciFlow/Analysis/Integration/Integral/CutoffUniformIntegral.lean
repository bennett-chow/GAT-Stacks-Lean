/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Integral.CutoffIntegrability

/-! # Uniform convergence of cutoff integrals -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace RicciFlow.Analysis.Integration.Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The integral error of a cutoff equal to one on a measurable set is
bounded by the absolute tail outside that set. -/
theorem abs_integral_cutoff_sub_le_tail
    {f χ : X → ℝ} {S : Set X} (hf : Integrable f μ)
    (hχm : AEStronglyMeasurable χ μ) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hS : MeasurableSet S) (hχS : ∀ x ∈ S, χ x = 1) :
    |(∫ x, χ x * f x ∂μ) - ∫ x, f x ∂μ| ≤ ∫ x in Sᶜ, |f x| ∂μ := by
  classical
  have hχf := hf.bdd_mul hχm (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hχ x).1] using (hχ x).2)
  rw [← integral_sub hχf hf]
  apply abs_integral_le_integral_abs.trans
  rw [← integral_indicator hS.compl]
  apply integral_mono_ae (hχf.sub hf).abs (hf.abs.indicator hS.compl)
  apply Eventually.of_forall
  intro x
  change |χ x * f x - f x| ≤ Sᶜ.indicator (fun x => |f x|) x
  by_cases hx : x ∈ S
  · simp only [hχS x hx, one_mul, sub_self, abs_zero,
      Set.indicator_of_notMem (show x ∉ Sᶜ from fun h => h hx), le_refl]
  · rw [Set.indicator_of_mem hx, ← sub_one_mul, abs_mul]
    have hb : |χ x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ x).1],
      by linarith [(hχ x).2]⟩
    exact mul_le_of_le_one_left (abs_nonneg _) hb

/-- Uniform absolute tails imply uniform convergence of the same cutoff
integrals, for an arbitrary family of measures and integrable signed functions. -/
theorem integral_cutoff_tendstoUniformlyOn
    {T : Type*} (ν : T → Measure X) {J : Set T} {f : T → X → ℝ}
    {χ : ℕ → X → ℝ} {S : ℕ → Set X}
    (hf : ∀ t ∈ J, Integrable (f t) (ν t))
    (hχm : ∀ j, ∀ t ∈ J, AEStronglyMeasurable (χ j) (ν t))
    (hχ : ∀ j x, χ j x ∈ Icc (0 : ℝ) 1)
    (hS : ∀ j, MeasurableSet (S j)) (hχS : ∀ j, ∀ x ∈ S j, χ j x = 1)
    (htail : ∀ ε > 0, ∀ᶠ j in atTop, ∀ t ∈ J, ∫ x in (S j)ᶜ, |f t x| ∂ν t < ε) :
    TendstoUniformlyOn (fun j t => ∫ x, χ j x * f t x ∂ν t)
      (fun t => ∫ x, f t x ∂ν t) atTop J := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [htail ε hε] with j hj
  intro t ht
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_integral_cutoff_sub_le_tail (hf t ht) (hχm j t ht)
    (hχ j) (hS j) (hχS j)).trans_lt (hj t ht)

end RicciFlow.Analysis.Integration.Integral

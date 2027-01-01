/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuous kernel densities are determined by their actual pairings

On a compact space with a finite measure positive on nonempty open sets,
continuous scalar densities are determined pointwise by all continuous-input
integrals. Positive action on nonnegative continuous inputs forces a
nonnegative density. The square tests are genuinely integrable.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- A continuous scalar density is determined pointwise by all its actual
continuous-input integrals against a finite measure with full open support. -/
theorem eq_of_continuous_pairings (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ φ : X → ℝ, Continuous φ → (∫ x, f x * φ x ∂μ) = ∫ x, g x * φ x ∂μ) : f = g := by
  have hc : Continuous (fun x => f x - g x) := hf.sub hg
  have hi : Integrable (fun x => (f x - g x) * (f x - g x)) μ :=
    integrableOn_univ.mp ((hc.mul hc).continuousOn.integrableOn_compact isCompact_univ)
  have hif : Integrable (fun x => f x * (f x - g x)) μ :=
    integrableOn_univ.mp ((hf.mul hc).continuousOn.integrableOn_compact isCompact_univ)
  have hig : Integrable (fun x => g x * (f x - g x)) μ :=
    integrableOn_univ.mp ((hg.mul hc).continuousOn.integrableOn_compact isCompact_univ)
  have he : (∫ x, (f x - g x) * (f x - g x) ∂μ) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub hif hig, h _ hc, sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f x - g x)) hi).mp he
  apply μ.eq_of_ae_eq _ hf hg
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hx)

/-- Positive action on all nonnegative continuous inputs gives a pointwise
nonnegative original continuous density. -/
theorem nonneg_of_continuous_nonneg_pairings (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {f : X → ℝ} (hf : Continuous f)
    (h : ∀ φ : X → ℝ, Continuous φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, f x * φ x ∂μ) :
    ∀ x, 0 ≤ f x := by
  let φ : X → ℝ := fun x => max (-f x) 0
  have hc : Continuous φ := hf.neg.max continuous_const
  have hφ : ∀ x, 0 ≤ φ x := fun _ => le_max_right _ _
  have he (x : X) : f x * φ x = -(φ x * φ x) := by
    by_cases hx : 0 ≤ f x
    · simp only [φ, max_eq_right (neg_nonpos.mpr hx), mul_zero, neg_zero]
    · have hx' : 0 ≤ -f x := (neg_nonneg.mpr (le_of_not_ge hx))
      simp only [φ, max_eq_left hx']
      ring
  have hi : Integrable (fun x => φ x * φ x) μ :=
    integrableOn_univ.mp ((hc.mul hc).continuousOn.integrableOn_compact isCompact_univ)
  have hle : (∫ x, φ x * φ x ∂μ) ≤ 0 := by
    have hh := h φ hc hφ
    simp only [he, integral_neg] at hh
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (φ x)) hi).mp
    (le_antisymm hle (integral_nonneg (fun x => mul_self_nonneg (φ x))))
  have hφzero : φ = 0 := μ.eq_of_ae_eq (hz.mono (fun x hx => mul_self_eq_zero.mp hx)) hc
    continuous_const
  intro x
  have hh := congrFun hφzero x
  have hb : -f x ≤ φ x := le_max_left _ _
  change φ x = 0 at hh
  linarith

end MeasureTheory

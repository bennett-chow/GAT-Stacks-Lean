/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Evaluation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Field energy from an actual reference-field error

Finite reference and difference energies imply finite energy of the
actual smooth field. On a probability source a pointwise bound on the
reference field supplies its domain and integral bound.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- Finite reference and difference energies produce the energy of the actual field. -/
theorem integrable_field_energy_of_difference
    (g : SmoothRiemannianMetric I M) (μ : Measure M)
    (V K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hD : Integrable (fun x => g.inner x (V x - K x) (V x - K x)) μ)
    (hK : Integrable (fun x => g.inner x (K x) (K x)) μ) :
    Integrable (fun x => g.inner x (V x) (V x)) μ ∧
      (∫ x, g.inner x (V x) (V x) ∂μ) ≤
        2 * ((∫ x, g.inner x (V x - K x) (V x - K x) ∂μ) +
          (∫ x, g.inner x (K x) (K x) ∂μ)) := by
  have hb (x : M) : g.inner x (V x) (V x) ≤
      2 * (g.inner x (V x - K x) (V x - K x) + g.inner x (K x) (K x)) := by
    have hn := metric_inner_self_nonneg g x (V x - K x - K x)
    have hid : g.inner x (V x) (V x) +
        g.inner x (V x - K x - K x) (V x - K x - K x) =
        2 * (g.inner x (V x - K x) (V x - K x) + g.inner x (K x) (K x)) := by
      simp only [map_sub, sub_apply]
      ring
    linarith
  have hd : Integrable (fun x => 2 *
      (g.inner x (V x - K x) (V x - K x) + g.inner x (K x) (K x))) μ :=
    (hD.add hK).const_mul 2
  have hi : Integrable (fun x => g.inner x (V x) (V x)) μ := by
    apply hd.mono' (contMDiff_metric_inner g V V).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x (V x))]
        using hb x
  refine ⟨hi, (integral_mono hi hd hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hD hK]

/-- On a probability source, a bounded reference field converts difference energy to full energy. -/
theorem integrable_field_energy_of_bounded_reference
    (g : SmoothRiemannianMetric I M) (μ : Measure M) [IsProbabilityMeasure μ]
    (V K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {A : ℝ} (hK : ∀ x, g.inner x (K x) (K x) ≤ A ^ 2)
    (hD : Integrable (fun x => g.inner x (V x - K x) (V x - K x)) μ) :
    Integrable (fun x => g.inner x (V x) (V x)) μ ∧
      (∫ x, g.inner x (V x) (V x) ∂μ) ≤
        2 * ((∫ x, g.inner x (V x - K x) (V x - K x) ∂μ) + A ^ 2) := by
  have hKi : Integrable (fun x => g.inner x (K x) (K x)) μ := by
    apply (integrable_const (A ^ 2)).mono'
      (contMDiff_metric_inner g K K).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x (K x))]
        using hK x
  have hKb : (∫ x, g.inner x (K x) (K x) ∂μ) ≤ A ^ 2 := by
    simpa using
      integral_mono hKi (integrable_const (A ^ 2)) hK
  have ht := integrable_field_energy_of_difference g μ V K hD hKi
  exact ⟨ht.1, ht.2.trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hKb) (by norm_num : (0 : ℝ) ≤ 2))⟩
end DifferentialGeometry.Geometry.Metric

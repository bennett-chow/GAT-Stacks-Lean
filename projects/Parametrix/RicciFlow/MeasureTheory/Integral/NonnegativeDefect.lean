/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
# Exact L1 loss for nonnegative densities

Almost-everywhere convergence and convergence of total masses determine the
remaining L1 distance. The reference measure may be infinite. This supplies the
measure-theoretic step in the Fisher-production atom argument; the actual
geometric densities and their convergence must be constructed separately.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace MeasureTheory

private theorem abs_sub_eq_add_sub_two_mul_min (a b : ℝ) :
    |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- For nonnegative integrable functions converging almost everywhere, the exact
limiting L1 loss is the excess of the limiting mass over the limit's mass.
The reference measure need not be finite. -/
theorem tendsto_integral_abs_sub_of_nonneg_of_tendsto_integral
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} [l.IsCountablyGenerated] {fs : ι → X → ℝ} {f : X → ℝ} {m : ℝ}
    (hfs : ∀ i, Integrable (fs i) μ) (hf : Integrable f μ)
    (hfs0 : ∀ i, 0 ≤ᵐ[μ] fs i) (hf0 : 0 ≤ᵐ[μ] f)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => fs i x) l (𝓝 (f x)))
    (hmass : Tendsto (fun i => ∫ x, fs i x ∂μ) l (𝓝 m)) :
    Tendsto (fun i => ∫ x, |fs i x - f x| ∂μ) l (𝓝 (m - ∫ x, f x ∂μ)) := by
  have hmin : Tendsto (fun i => ∫ x, min (fs i x) (f x) ∂μ) l
      (𝓝 (∫ x, f x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence f
    · exact Filter.Eventually.of_forall fun i => ((hfs i).inf hf).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun i => ?_
      filter_upwards [hfs0 i, hf0] with x hix hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg (le_min hix hx)] using
        (min_le_right (fs i x) (f x))
    · exact hf
    · filter_upwards [hlim] with x hx
      simpa only [min_self] using hx.min (tendsto_const_nhds (x := f x))
  have heq (i : ι) : (∫ x, |fs i x - f x| ∂μ) =
      (∫ x, fs i x ∂μ) + (∫ x, f x ∂μ) - 2 * ∫ x, min (fs i x) (f x) ∂μ := by
    simp_rw [abs_sub_eq_add_sub_two_mul_min]
    have hmi : Integrable (fun x => min (fs i x) (f x)) μ := (hfs i).inf hf
    have hai : Integrable (fun x => fs i x + f x) μ := (hfs i).add hf
    rw [integral_sub hai (hmi.const_mul 2),
      integral_add (hfs i) hf, integral_const_mul]
  simp_rw [heq]
  have he : m + (∫ x, f x ∂μ) - 2 * (∫ x, f x ∂μ) = m - ∫ x, f x ∂μ := by ring
  simpa only [he] using (hmass.add (tendsto_const_nhds (x := ∫ x, f x ∂μ))).sub
    (hmin.const_mul 2)
end MeasureTheory

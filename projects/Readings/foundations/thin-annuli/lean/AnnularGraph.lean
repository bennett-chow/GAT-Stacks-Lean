import DifferentialGeometry.Geometry.Curvature.DiskGauss
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Intrinsic boundary turning of a regularized conformal annulus

Run `lake lean AnnularGraph.lean` at DifferentialGeometry revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f (Lean 4.35.0-rc3).
In the graph calculation b is the original boundary speed, h the conormal
pairing, and q the auxiliary plane-circle radius on the chosen boundary.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

#check DifferentialGeometry.Geometry.diskMap_curvature_density_le_sectional

namespace RicciFlowStacks.AnnularGraph

def graphDensity (b h q : ℝ) : ℝ := (b ^ 2 * h - q ^ 2) / (b ^ 2 + q ^ 2)

private theorem density_error_le (b h q : ℝ) (hq : 0 < q) :
    |graphDensity b h q - h| ≤ 1 + |h| := by
  have hden : 0 < b ^ 2 + q ^ 2 := by positivity
  have hfrac : q ^ 2 / (b ^ 2 + q ^ 2) ≤ 1 := by
    rw [div_le_one hden]
    linarith [sq_nonneg b]
  have hid : graphDensity b h q - h = -(q ^ 2 / (b ^ 2 + q ^ 2)) * (1 + h) := by
    unfold graphDensity
    field_simp
    ring
  rw [hid, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ q ^ 2 / (b ^ 2 + q ^ 2))]
  calc _ ≤ 1 * |1 + h| := mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
       _ ≤ 1 + |h| := by simpa using abs_add_le (1 : ℝ) h

-- BEGIN READER integrated_boundary_error
theorem integrated_boundary_error {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {b h : α → ℝ} (hb : Measurable b) (hh : Measurable h)
    (hinteg : Integrable h μ) (hregular : ∀ᵐ x ∂μ, b x ≠ 0)
    {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) (hlim : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |graphDensity (b x) (h x) (q n) - h x| ∂μ) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : Measurable (fun x => |graphDensity (b x) (h x) (q n) - h x|) := by
    unfold graphDensity
    fun_prop
  have hdom : Integrable (fun x => 1 + |h x|) μ := (integrable_const 1).add hinteg.abs
  have hconv := tendsto_integral_of_dominated_convergence
    (F := fun n x => |graphDensity (b x) (h x) (q n) - h x|) (f := fun _ => (0 : ℝ))
    (fun x => 1 + |h x|) (fun n => (hmeas n).aestronglyMeasurable) hdom
    (fun n => Eventually.of_forall fun x => by
      simpa using density_error_le (b x) (h x) (q n) (hq n)) (by
      filter_upwards [hregular] with x hx
      have hcont : ContinuousAt (fun y : ℝ => |graphDensity (b x) (h x) y - h x|) 0 := by
        unfold graphDensity
        fun_prop (disch := simp [hx])
      simpa [Function.comp_def, graphDensity, hx] using hcont.tendsto.comp hlim)
  simpa using hconv
-- END READER integrated_boundary_error

-- BEGIN READER bound_on_each_arc
theorem bound_on_each_arc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f h : α → ℝ} (hf : Integrable f μ) (hh : Integrable h μ) (arc : Set α) :
    |(∫ x in arc, |f x| ∂μ) - ∫ x in arc, |h x| ∂μ| ≤ ∫ x, |f x - h x| ∂μ := by
  rw [← integral_sub hf.abs.integrableOn hh.abs.integrableOn]
  calc
    _ ≤ ∫ x in arc, abs (|f x| - |h x|) ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ.restrict arc) (fun x => |f x| - |h x|))
    _ ≤ ∫ x in arc, |f x - h x| ∂μ := by
      apply integral_mono (hf.abs.sub hh.abs).abs.integrableOn (hf.sub hh).abs.integrableOn
      intro x
      change |(|f x| - |h x|)| ≤ |f x - h x|
      simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le (f x) (h x)
    _ ≤ _ := setIntegral_le_integral (hf.sub hh).abs (Eventually.of_forall fun x => abs_nonneg _)
-- END READER bound_on_each_arc

end RicciFlowStacks.AnnularGraph

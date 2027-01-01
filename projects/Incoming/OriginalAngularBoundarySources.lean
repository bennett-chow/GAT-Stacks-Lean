/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAngularBoundary
import OriginalFixedChartMeasureSources

/-! # Rotation and the center value -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- For every unit rotation take the boundary data relative to the
same center. A convex boundary maximum principle implies the mean
inequality on the original circle. -/
def nativeRotationMeanContract : Prop :=
  ∀ g : ℂ → ℝ, ContinuousOn g (Metric.sphere 0 1) →
    ∀ S : Set C(↥(Metric.sphere (0 : ℂ) 1), ℝ), Convex ℝ S →
    (∀ f ∈ S, ∃ z, 0 ≤ f z) →
    (∀ a : ℂ, ‖a‖ = 1 → ∃ f ∈ S, ∀ z, f z = g (a * z.val) - g 0) →
    g 0 ≤ Real.circleAverage g 0 1

open Metric

/-- Rotating the boundary and then evaluating the average at
any point gives the very same circle mean relative to the center. -/
theorem native_rotation_mean : nativeRotationMeanContract := by
  intro g hg S hs hm hr
  let K := ↥(sphere (0 : ℂ) 1)
  have ha (t : ℝ) : ‖circleMap 0 1 t‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one t)
  have hh : Continuous (fun p : ℝ × K => g (circleMap 0 1 p.1 * p.2.val) - g 0) := by
    refine (hg.comp_continuous (((continuous_circleMap _ _).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) ?_).sub continuous_const
    intro p
    apply mem_sphere_zero_iff_norm.mpr
    change ‖circleMap 0 1 p.1 * p.2.val‖ = 1
    rw [norm_mul, ha, mem_sphere_zero_iff_norm.mp p.2.property, one_mul]
  let H : C(ℝ × K, ℝ) := ⟨_, hh⟩
  have hmem (t : ℝ) : H.curry t ∈ S := by
    obtain ⟨f, hf, h⟩ := hr _ (ha t)
    have he : f = H.curry t := ContinuousMap.ext h
    exact he ▸ hf
  obtain ⟨z, hz⟩ := native_angular_boundary S hs hm _ H.curry.continuous hmem
  have hz' : z.val ∈ Set.range (circleMap 0 1) := by
    rw [range_circleMap, abs_one]
    exact z.property
  obtain ⟨θ, hθ⟩ := hz'
  have he (t : ℝ) : H.curry t z = g (circleMap 0 1 (t + θ)) - g 0 := by
    change g (circleMap 0 1 t * z.val) - g 0 = _
    rw [← hθ, circleMap_zero_mul, one_mul]
  apply sub_nonneg.mp
  have hd := Real.circleAverage_fun_sub (hg.circleIntegrable zero_le_one)
    (circleIntegrable_const (g 0) 0 1)
  rw [Real.circleAverage_const] at hd
  rw [← hd, Real.circleAverage_eq_integral_add θ]
  simpa only [he] using hz

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_rotation_mean))

end DifferentialGeometry.PDE.RicciFlow
end

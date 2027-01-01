/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.JointSubmean
import RicciFlow.Analysis.Elliptic.LeviMean

/-! # Recording a boundary average as a corrected mean test -/

open MeasureTheory Function Set
open scoped ContDiff

namespace Real.LeviMean

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  {d : LeviMean Y} {f : Y → ℝ}

/-- A test whose center and averaging probability are those of a
particular disk. The correction is computed upstairs, in a single
choice of lift. -/
def IsBoundaryTest (d : LeviMean Y) (ν : Measure Circle) (φ : ℂ → Y) (g : ℂ → ℝ) : Prop :=
  d.center = φ 0 ∧ d.μ = ν.map (fun i : Circle => φ i) ∧
    d.background = (∫ i : Circle, g i ∂ν) - g 0

/-- Transfer a submean inequality downstairs. Only the values on the
center and the boundary of the chosen disk enter the transfer. -/
theorem IsBoundaryTest.of_submean [BorelSpace Y] {ν : Measure Circle} [IsProbabilityMeasure ν]
    {φ : ℂ → Y} {g F : ℂ → ℝ} (test : d.IsBoundaryTest ν φ g)
    (hf : Continuous f) (hφ : Continuous φ) (hg : Continuous g)
    (eq : ∀ z : ℂ, ‖z‖ ≤ 1 → F z = g z + f (φ z))
    (inequality : F 0 ≤ ∫ i : Circle, F i ∂ν) : d.Tests 0 f := by
  have c : Continuous (fun i : Circle => φ i) := hφ.comp continuous_subtype_val
  have cg : Continuous (fun i : Circle => g i) := hg.comp continuous_subtype_val
  have ig : Integrable (fun i : Circle => g i) ν :=
    cg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have iff' : Integrable (fun i : Circle => f (φ i)) ν :=
    (hf.comp c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have feq : (fun i : Circle => F i) = fun i : Circle => g i + f (φ i) :=
    funext fun i => eq i (Circle.norm_coe i).le
  rw [eq 0 (by simp), feq, integral_add ig iff'] at inequality
  unfold Tests
  rw [test.1, test.2.1, test.2.2, integral_map c.measurable.aemeasurable
    hf.measurable.aestronglyMeasurable]
  linarith

/-- On a collar where the function is constant the mean correction
itself decides the test. -/
theorem tests_of_constant {k : ℝ} (same : ∀ y ∈ d.carrier, f y = k)
    (nonneg : 0 ≤ d.background) : d.Tests 0 f := by
  let _ := d.prob
  have eq : f =ᵐ[d.μ] fun _ => k := d.supported.mono fun x hx => same x hx
  unfold Tests
  rw [same _ d.mem, integral_congr_ae eq, integral_const, probReal_univ, one_smul]
  linarith

end Real.LeviMean

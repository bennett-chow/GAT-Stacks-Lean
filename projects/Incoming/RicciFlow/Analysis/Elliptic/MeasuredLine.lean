/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LeviNecessity
import RicciFlow.Analysis.Elliptic.MeanRegistration
import RicciFlow.Analysis.Elliptic.StrictMeans

/-! # Recovering a directional form value from chart tests

The chart primitive only has to be identified on arbitrarily small
test disks. We use a single smooth germ, represented by a globally
smooth function on the parameter plane.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace Real

variable {Y I : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- A directional value is measured by the quarter Laplacian of F.
On arbitrarily small disks F is the potential plus the local
primitive, with exactly the correction term of the test. -/
def MeasuresLevi (D : I → LeviMean Y) (y : Y) (f : Y → ℝ) (q : ℝ) : Prop :=
  ∃ F : ℂ → ℝ, ContDiff ℝ ∞ F ∧ Complex.diskLevi F 0 = q ∧
    ∀ N ∈ 𝓝 y, ∀ ε : ℝ, 0 < ε →
      ∃ (j : I) (r : ℝ) (ν : Measure Circle) (φ : ℂ → Y) (g : ℂ → ℝ),
        (D j).carrier ⊆ N ∧ 0 < r ∧ r < ε ∧ IsProbabilityMeasure ν ∧ ν.IsMulRightInvariant ∧
        Continuous φ ∧ Continuous g ∧ (D j).IsBoundaryTest ν φ g ∧
        φ 0 = y ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → F (r * z) = g z + f (φ z)

variable [BorelSpace Y] {D : I → LeviMean Y} {y : Y} {f : Y → ℝ} {q : ℝ}

/-- Read a corrected test as an ordinary mean bound for the smooth lift. -/
theorem LeviMean.IsBoundaryTest.to_submean {d : LeviMean Y} {ν : Measure Circle}
    [IsProbabilityMeasure ν] {φ : ℂ → Y} {g F : ℂ → ℝ} (test : d.IsBoundaryTest ν φ g)
    (hf : Continuous f) (hφ : Continuous φ) (hg : Continuous g)
    (eq : ∀ z : ℂ, ‖z‖ ≤ 1 → F z = g z + f (φ z))
    (weak : d.Tests 0 f) : F 0 ≤ ∫ i : Circle, F i ∂ν := by
  have c : Continuous (fun i : Circle => φ i) := hφ.comp continuous_subtype_val
  have cg : Continuous (fun i : Circle => g i) := hg.comp continuous_subtype_val
  have ig : Integrable (fun i : Circle => g i) ν :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iff' : Integrable (fun i : Circle => f (φ i)) ν :=
    (hf.comp c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have feq : (fun i : Circle => F i) = fun i : Circle => g i + f (φ i) :=
    funext fun i => eq i (Circle.norm_coe i).le
  rw [eq 0 (by simp), feq, integral_add ig iff']
  unfold LeviMean.Tests at weak
  rw [test.1, test.2.1, test.2.2, integral_map c.measurable.aemeasurable
    hf.measurable.aestronglyMeasurable] at weak
  linarith

/-- A neighborhood with a positive margin supplies weak tests on all
its carriers. A negative measured value would contradict one of them. -/
theorem MeasuresLevi.nonneg (line : MeasuresLevi D y f q)
    (cf : Continuous f) (strict : HasStrictMeans D y f) : 0 ≤ q := by
  obtain ⟨F, smooth, rfl, disks⟩ := line
  obtain ⟨c, hc, N, hn, _, tests⟩ := strict
  apply Complex.diskLevi_nonneg_of_submean smooth
  intro ε he
  obtain ⟨j, r, ν, φ, g, sub, hr, re, hp, hi, hφ, hg, test, _, eq⟩ := disks N hn ε he
  refine ⟨r, ν, hr, re, hp, hi, ?_⟩
  have h := test.to_submean (F := fun z => F (r * z)) cf hφ hg eq ((tests j sub).mono hc.le)
  simpa only [mul_zero] using h

end Real

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitSolution
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Does the equation determine a measure on the compactification?

A proposed extension is determined by its restriction if it gives no
mass to the omitted set. Both sides of the equation need this property.
-/

open Set

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ι : X → Y} {μ : Measure X} {M ν : Measure Y}
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {f g : Y → ℝ} {h : ℝ}

/-- The exponential weight is compatible with pushforward when both
potentials descend. No injectivity of the map is required. -/
theorem exponentialStep_map (hi : Measurable ι) (hf : Measurable f) (hg : Measurable g) :
    (exponentialStep μ h (f ∘ ι) (g ∘ ι)).map ι = exponentialStep (μ.map ι) h f g := by
  have meas : Measurable (fun y => ENNReal.ofReal (Real.exp ((g y - f y) / (2 * h)))) :=
    ((hg.sub hf).div_const (2 * h)).exp.ennreal_ofReal
  ext1 s hs
  rw [Measure.map_apply hi hs, exponentialStep, exponentialStep, withDensity_apply _ (hi hs),
    withDensity_apply _ hs, setLIntegral_map hs meas hi]
  rfl

/-- Identify both restricted measures with pushforwards from the
regular part. Each null-complement assumption is used once. -/
theorem SolvesExponentialStep.extend {U : Set Y}
    (sol : SolvesExponentialStep P m μ h (f ∘ ι) (g ∘ ι))
    (hi : Measurable ι) (hf : Measurable f) (hg : Measurable g)
    (mass : M.restrict U = (m (g ∘ ι)).map ι) (vol : ν.restrict U = μ.map ι)
    (hm : ∀ᵐ y ∂M, y ∈ U) (hv : ∀ᵐ y ∂ν, y ∈ U) :
    M = exponentialStep ν h f g := by
  rw [Measure.restrict_eq_self_of_ae_mem hm] at mass
  rw [Measure.restrict_eq_self_of_ae_mem hv] at vol
  rw [mass, sol.2, exponentialStep_map hi hf hg, vol]

end MeasureTheory

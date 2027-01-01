/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.ContinuousMap.Basic

/-! # Continuous representatives of local kernel densities

A coordinate kernel density is only defined on a comparison domain. Multiply
by a cutoff compactly supported in that domain, then extend by zero. This
constructs the globally continuous representatives needed by compact-open
Arzela--Ascoli without requiring a common comparison domain for all indices.
-/
noncomputable section
open Set Function Topology
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The actual local real density times a compact cutoff, extended by zero.
The density is converted to ENNReal only after extension, avoiding the
noncontinuity of extended-real multiplication at zero times infinity. -/
def cutoffExtendedKernelDensity (U : TopologicalSpace.Opens X)
    (χ f : U → ℝ) : X → ℝ≥0∞ :=
  fun x => ENNReal.ofReal (Subtype.val.extend (fun y : U => χ y * f y) 0 x)

/-- Every local continuous density and compact continuous cutoff gives a
continuous global density; domains may vary with the approximation index. -/
theorem cutoffExtendedKernelDensity_continuous
    (U : TopologicalSpace.Opens X) (χ f : U → ℝ)
    (hχ : Continuous χ) (hf : Continuous f) (hsupp : HasCompactSupport χ) :
    Continuous (cutoffExtendedKernelDensity U χ f) := by
  exact ENNReal.continuous_ofReal.comp
    (HasCompactSupport.continuous_extend_zero U.isOpen (hχ.mul hf) hsupp.mul_right)

omit [T2Space X] in
/-- On the actual comparison domain the representative has exactly the
cutoff kernel density, with no change in its geometric argument. -/
theorem cutoffExtendedKernelDensity_apply
    (U : TopologicalSpace.Opens X) (χ f : U → ℝ) (x : U) :
    cutoffExtendedKernelDensity U χ f x = ENNReal.ofReal (χ x * f x) := by
  unfold cutoffExtendedKernelDensity
  rw [Subtype.val_injective.extend_apply]

omit [T2Space X] in
/-- The representative vanishes outside the actual comparison domain. -/
theorem cutoffExtendedKernelDensity_eq_zero
    (U : TopologicalSpace.Opens X) (χ f : U → ℝ) {x : X} (hx : x ∉ U) :
    cutoffExtendedKernelDensity U χ f x = 0 := by
  unfold cutoffExtendedKernelDensity
  rw [Function.extend_apply' _ _ _ (by
    rintro ⟨y, rfl⟩
    exact hx y.property)]
  exact ENNReal.ofReal_zero

omit [T2Space X] in
/-- Wherever the cutoff is one, the representative is the original local
kernel density. Exhaustion cutoffs therefore preserve every fixed compact
Dirichlet comparison eventually. -/
theorem cutoffExtendedKernelDensity_apply_of_one
    (U : TopologicalSpace.Opens X) (χ f : U → ℝ) (x : U) (hx : χ x = 1) :
    cutoffExtendedKernelDensity U χ f x = ENNReal.ofReal (f x) := by
  rw [cutoffExtendedKernelDensity_apply, hx, one_mul]

end RicciFlow.VolumeDichotomy

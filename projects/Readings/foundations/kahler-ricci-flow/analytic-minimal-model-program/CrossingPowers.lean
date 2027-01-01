/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The strict discrepancy threshold on a complex polydisk

We use ordinary area in each complex coordinate. Negative powers of
zero are assigned Lean's real value at zero. The coordinate hyperplanes
are null, and every comparison involving a pole will be made off them.
-/

open Set Metric Filter
open scoped Topology

namespace MeasureTheory

/-- A single exponent greater than one works simultaneously for the
whole finite list, including zero discrepancies in unused coordinates. -/
theorem exists_discrepancy_power {ι : Type*} [Finite ι] {a : ι → ℝ} (ha : ∀ i, -1 < a i) :
    ∃ p : ℝ, 1 < p ∧ ∀ i, -1 < a i * p := by
  have near : ∀ᶠ p : ℝ in 𝓝 1, ∀ i, -1 < a i * p := by
    refine eventually_all.2 fun i => ?_
    exact (continuousAt_const.mul continuousAt_id).eventually
      (lt_mem_nhds (by simpa using ha i : -1 < a i * (1 : ℝ)))
  exact (near.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi 1))).exists.imp fun p hp => ⟨hp.2, hp.1⟩

/-- The factor two in the exponent matches the real dimension of one
complex coordinate. Area, rather than radial length, is being used. -/
theorem integrable_complex_power {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun z : ℂ => ‖z‖ ^ (2 * a)) (ball 0 1) volume := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -(2 * a)) ?_ ?_ ?_ ?_
  · simp [Complex.finrank_real_complex]
  · rw [Complex.finrank_real_complex]
    push_cast
    linarith
  · filter_upwards with z
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) (2 * a)),
      neg_neg, one_mul, le_refl]
  · exact ((measurable_id (α := ℂ)).norm.pow_const (2 * a)).aestronglyMeasurable

variable {ι : Type*} [Fintype ι]

/-- Product area on the open unit polydisk. -/
noncomputable def polydiskArea (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi (fun _ : ι => volume.restrict (ball (0 : ℂ) 1))

/-- The elementary normal crossings integral. -/
theorem integrable_crossing_power {a : ι → ℝ} (ha : ∀ i, -1 < a i) :
    Integrable (fun z : ι → ℂ => ∏ i, ‖z i‖ ^ (2 * a i)) (polydiskArea ι) :=
  Integrable.fintype_prod (f := fun i z => ‖z‖ ^ (2 * a i))
    (μ := fun _ => volume.restrict (ball (0 : ℂ) 1))
    fun i => integrable_complex_power (ha i)

/-- All coordinates are simultaneously in the punctured unit disk
almost everywhere. -/
theorem ae_polydisk_area :
    ∀ᵐ z ∂polydiskArea ι, ∀ i, 0 < ‖z i‖ ∧ ‖z i‖ < 1 := by
  refine eventually_all.2 fun i => ?_
  unfold polydiskArea
  have ne := Measure.ae_eval_ne
    (fun _ : ι => volume.restrict (ball (0 : ℂ) 1)) i 0
  have mem : ∀ᵐ z ∂polydiskArea ι, z i ∈ ball (0 : ℂ) 1 :=
    (Measure.quasiMeasurePreserving_eval _ i).ae
      (ae_restrict_mem measurableSet_ball)
  filter_upwards [ne, mem] with z hz hz'
  exact ⟨norm_pos_iff.mpr hz, by simpa using hz'⟩

end MeasureTheory

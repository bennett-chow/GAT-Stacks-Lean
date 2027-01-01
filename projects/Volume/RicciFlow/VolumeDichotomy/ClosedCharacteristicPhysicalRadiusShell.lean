/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPhysicalTimeSlab
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Radius-shell packing at elapsed times of a maximal characteristic -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

/-- A physical packing estimate below radius c r gives the open-shell tests for
any prescribed sequence of cutoff radii. The loss from replacing r by 2δ/c is
a fixed multiplicative constant, independent of the cutoff and of the open test. -/
theorem eventual_elapsed_mass_of_physical_radius_packing
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (τ F : X → ℝ) (R : X → ℝ≥0∞) (ν : ℝ → Measure X)
    (a b cap B : ℝ) (c : ℝ≥0) (hc : 0 < c)
    (packing : ∀ r : ℝ≥0, 0 < r → r < 1 → ∀ U : Set X, IsOpen U →
      (∀ y ∈ U, τ y ∈ Icc a b → R y ∈ Ioo 0 ((c*r : ℝ≥0) : ℝ≥0∞) ∧ F y ≤ cap) →
      (∫⁻ t in Icc a b, ν t U) ≤ ENNReal.ofReal (B * (r : ℝ)^3 * Real.sqrt r))
    (δ : ℕ → ℝ) (hd : ∀ n, 0 < δ n) (tend : Tendsto δ atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ U : Set X, IsOpen U →
      (∀ y ∈ U, τ y ∈ Icc a b → F y < cap ∧
        R y ∈ Ioo (ENNReal.ofReal (δ n)) (ENNReal.ofReal (2 * δ n))) →
      (∫⁻ s in Icc (a-b) 0, ν (b+s) U) ≤ ENNReal.ofReal (C * δ n ^ 3 * Real.sqrt (δ n)) := by
  let k : ℝ := 2 / (c : ℝ)
  have cpos : (0 : ℝ) < c := hc
  have kp : 0 < k := div_pos (by norm_num) cpos
  have small : Tendsto (fun n => k * δ n) atTop (𝓝 0) := by simpa using tend.const_mul k
  refine ⟨B * k^3 * Real.sqrt k,?_⟩
  filter_upwards [small.eventually (Iio_mem_nhds zero_lt_one)] with n hn
  intro U op shell
  let r : ℝ≥0 := ⟨k * δ n,(mul_pos kp (hd n)).le⟩
  have identity : ENNReal.ofReal (2 * δ n) = ((c*r : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    change 2 * δ n = (c : ℝ) * ((2 / (c : ℝ)) * δ n)
    field_simp [cpos.ne']
  have estimate := packing r (mul_pos kp (hd n)) hn U op (by
    intro y hy time
    obtain ⟨capY,lo,hi⟩ := shell y hy time
    exact ⟨⟨bot_le.trans_lt lo,hi.trans_eq identity⟩,capY.le⟩)
  rw [characteristic_integral_on_physical_time_slab a b (fun t => ν t U)]
  refine estimate.trans_eq ?_
  change ENNReal.ofReal (B * (k * δ n)^3 * Real.sqrt (k * δ n)) = _
  rw [Real.sqrt_mul kp.le]
  congr 1
  ring

end RicciFlow.VolumeDichotomy

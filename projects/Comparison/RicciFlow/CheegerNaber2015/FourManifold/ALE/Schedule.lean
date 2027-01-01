/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-! Choosing original adjacent charts with errors tending monotonically to zero. -/
noncomputable section
open Filter
open scoped Topology
namespace DifferentialGeometry.FourManifold

/-- A nondecreasing accuracy level, diverging on one entire outward dyadic tail,
with every selected index past the threshold for its own level. -/
theorem exists_outward_accuracy_schedule (t : ℕ → ℕ) :
    ∃ (b : ℕ) (L : ℕ → ℕ), Monotone L ∧ Tendsto L atTop atTop ∧
      ∀ i, t (L i) ≤ b + i := by
  classical
  let b := t 0
  let L (i : ℕ) := Nat.findGreatest (fun j => t j ≤ b+i) i
  have hL : Monotone L := fun i j hij => Nat.findGreatest_mono
    (fun k (hk : t k ≤ b+i) => hk.trans (Nat.add_le_add_left hij b)) hij
  refine ⟨b,L,hL,tendsto_atTop.mpr ?_,fun i =>
    Nat.findGreatest_spec (P := fun j => t j ≤ b+i) (Nat.zero_le i)
      (show t 0 ≤ b+i by dsimp [b]; omega)⟩
  intro k
  filter_upwards [eventually_ge_atTop (max k (t k))] with i hi
  exact Nat.le_findGreatest ((le_max_left ..).trans hi)
    (show t k ≤ b+i by have := (le_max_right k (t k)).trans hi; omega)

/-- A decreasing positive minorant of all the chart tolerances encountered so far. -/
theorem exists_antitone_positive_minorant (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ d : ℕ → ℝ, Antitone d ∧ (∀ i, 0 < d i) ∧ ∀ i, d i ≤ ε i := by
  let d : ℕ → ℝ := Nat.rec (ε 0) (fun i x => min (ε (i+1)) x)
  have hd (i : ℕ) : d (i+1) = min (ε (i+1)) (d i) := rfl
  refine ⟨d,antitone_nat_of_succ_le (fun i => hd i ▸ min_le_right ..),?_,?_⟩
  · intro i
    induction i with
    | zero => exact hε 0
    | succ i ih => exact lt_min (hε _) ih
  · intro i
    cases i with
    | zero => exact le_rfl
    | succ i => exact min_le_left ..

end DifferentialGeometry.FourManifold

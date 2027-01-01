/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Hongzhou Lin, Bennett Chow (Codex-assisted)
-/
/-
Adapted from Hongzhou Lin's Apache-2.0-licensed
DifferentialGeometry/Analysis/NormedRing/CommutatorContraction.lean,
qinz1yang/differential-geometry commit fd2f07fba4c6c102ba626c59153ad98da8f0d442.
The upstream portions retain their Apache 2.0 license; the notice above concerns
new contributions only.
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative commutators of units close to the identity -/

noncomputable section

open Set Filter
open scoped Topology commutatorElement

namespace MonoidHom

section NormedRing

variable {G R : Type*} [Group G] [NormedRing R]

def unitDeviation (ρ : G →* Rˣ) (a : G) : ℝ :=
  max ‖(ρ a).val - 1‖ ‖(ρ a⁻¹).val - 1‖

theorem unitDeviation_nonneg (ρ : G →* Rˣ) (a : G) : 0 ≤ unitDeviation ρ a :=
  (norm_nonneg _).trans (le_max_left _ _)

theorem norm_sub_one_le_unitDeviation (ρ : G →* Rˣ) (a : G) :
    ‖(ρ a).val - 1‖ ≤ unitDeviation ρ a := le_max_left _ _

theorem norm_inv_sub_one_le_unitDeviation (ρ : G →* Rˣ) (a : G) :
    ‖(ρ a⁻¹).val - 1‖ ≤ unitDeviation ρ a := le_max_right _ _

@[simp] theorem unitDeviation_one (ρ : G →* Rˣ) : unitDeviation ρ 1 = 0 := by
  simp [unitDeviation]

@[simp] theorem unitDeviation_inv (ρ : G →* Rˣ) (a : G) :
    unitDeviation ρ a⁻¹ = unitDeviation ρ a := by
  simp only [unitDeviation, inv_inv, max_comm]

variable [NormOneClass R]

theorem norm_inv_le_two_of_unitDeviation_le (ρ : G →* Rˣ) {a : G}
    (ha : unitDeviation ρ a ≤ 1 / 16) :
    ‖(ρ a⁻¹).val‖ ≤ 2 := by
  have h := norm_add_le ((ρ a⁻¹).val - 1) (1 : R)
  rw [sub_add_cancel, norm_one] at h
  linarith [norm_inv_sub_one_le_unitDeviation ρ a]

theorem norm_commutator_sub_one_le_of_unitDeviation_le (ρ : G →* Rˣ) {a b : G}
    (ha : unitDeviation ρ a ≤ 1 / 16) (hb : unitDeviation ρ b ≤ 1 / 16) :
    ‖(ρ ⁅a, b⁆).val - 1‖ ≤ 8 * unitDeviation ρ a * unitDeviation ρ b := by
  have ha0 := unitDeviation_nonneg ρ a
  have hb0 := unitDeviation_nonneg ρ b
  calc
    ‖(ρ ⁅a, b⁆).val - 1‖
        ≤ 2 * ‖(ρ a⁻¹).val‖ * ‖(ρ b⁻¹).val‖ * ‖(ρ a).val - 1‖ * ‖(ρ b).val - 1‖ := by
      simpa only [commutatorElement_def, map_mul, map_inv] using
        norm_commutator_units_sub_one_le (ρ a) (ρ b)
    _ ≤ 2 * 2 * 2 * unitDeviation ρ a * unitDeviation ρ b := by
      gcongr
      · exact norm_inv_le_two_of_unitDeviation_le ρ ha
      · exact norm_inv_le_two_of_unitDeviation_le ρ hb
      · exact norm_sub_one_le_unitDeviation ρ a
      · exact norm_sub_one_le_unitDeviation ρ b
    _ = 8 * unitDeviation ρ a * unitDeviation ρ b := by ring

theorem unitDeviation_commutator_le (ρ : G →* Rˣ) {a b : G}
    (ha : unitDeviation ρ a ≤ 1 / 16) (hb : unitDeviation ρ b ≤ 1 / 16) :
    unitDeviation ρ ⁅a, b⁆ ≤ 8 * unitDeviation ρ a * unitDeviation ρ b := by
  apply max_le (norm_commutator_sub_one_le_of_unitDeviation_le ρ ha hb)
  rw [commutatorElement_inv]
  calc
    ‖(ρ ⁅b, a⁆).val - 1‖ ≤ 8 * unitDeviation ρ b * unitDeviation ρ a :=
      norm_commutator_sub_one_le_of_unitDeviation_le ρ hb ha
    _ = 8 * unitDeviation ρ a * unitDeviation ρ b := by ring

theorem unitDeviation_commutator_contract (ρ : G →* Rˣ) {a b : G}
    (ha : unitDeviation ρ a ≤ 1 / 16) (hb : unitDeviation ρ b ≤ 1 / 16) :
    unitDeviation ρ ⁅a, b⁆ ≤ (1 / 2) * unitDeviation ρ a := by
  calc
    unitDeviation ρ ⁅a, b⁆ ≤ 8 * unitDeviation ρ a * unitDeviation ρ b :=
      unitDeviation_commutator_le ρ ha hb
    _ ≤ 8 * unitDeviation ρ a * (1 / 16) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) (unitDeviation_nonneg ρ a))
    _ = (1 / 2) * unitDeviation ρ a := by ring

end NormedRing

end MonoidHom

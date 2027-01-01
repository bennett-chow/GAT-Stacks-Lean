/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Tip.Green

/-! # Actual shifted coordinates for the local Bryant profile equation

The eigenvalues of the four-dimensional divided system are zero, minus two,
and minus three halves. The coordinates below diagonalize its linear part.
-/
noncomputable section
namespace BryantFour.Tip

/-- The singular linear part in the divided profile variables `(a,c,z)`. -/
def linearPart : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) where
  toFun v := (-3 * v.1 / 2 + v.2.1 / 2, -3 * v.2.1 + v.2.2 / 2,
    -6 * v.2.1 + v.2.2)
  map_add' v w := by ext <;> dsimp <;> ring
  map_smul' c v := by ext <;> dsimp <;> ring
  cont := by fun_prop

/-- The genuine coordinate equivalence to `(w,q,p)`, including its inverse. -/
def coordinates : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) where
  toFun v := (v.2.2 - 2 * v.2.1, (6 * v.2.1 - v.2.2) / 4,
    v.1 + (6 * v.2.1 - v.2.2) / 4 - (v.2.2 - 2 * v.2.1) / 12)
  invFun v := (v.2.2 - v.2.1 + v.1 / 12, v.2.1 + v.1 / 4, 2 * v.2.1 + 3 * v.1 / 2)
  left_inv v := by ext <;> dsimp <;> ring
  right_inv v := by ext <;> dsimp <;> ring
  map_add' v w := by ext <;> dsimp <;> ring
  map_smul' c v := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The stationary initial value of the divided variables. -/
def initial (k : ℝ) : ℝ × ℝ × ℝ := (k, 3 * k, 18 * k)

/-- The prescribed initial value lies in the kernel of the singular part. -/
theorem linearPart_initial (k : ℝ) : linearPart (initial k) = 0 := by
  ext <;> simp [linearPart, initial] <;> ring

/-- Conjugacy of actual continuous linear maps, not formal derivative symbols. -/
theorem coordinates_linearPart (v : ℝ × ℝ × ℝ) :
    coordinates (linearPart v) = BryantFour.Green.linearPart (coordinates v) := by
  ext <;> simp only [coordinates, linearPart, BryantFour.Green.linearPart,
    ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] <;> ring

/-- The inverse conjugacy used to reconstruct the original divided equation. -/
theorem linearPart_coordinates_symm (v : ℝ × ℝ × ℝ) :
    linearPart (coordinates.symm v) = coordinates.symm (BryantFour.Green.linearPart v) := by
  apply coordinates.injective
  simp only [coordinates_linearPart, ContinuousLinearEquiv.apply_symm_apply]

/-- The inverse transformation is uniformly bounded in the maximum norm. -/
theorem abs_coordinates_symm_fst_le (v : ℝ × ℝ × ℝ) : |(coordinates.symm v).1| ≤ 3 * ‖v‖ := by
  have hw : |v.1| ≤ ‖v‖ := by simpa using norm_fst_le v
  have hq : |v.2.1| ≤ ‖v‖ := by simpa using (norm_fst_le v.2).trans (norm_snd_le v)
  have hp : |v.2.2| ≤ ‖v‖ := by simpa using (norm_snd_le v.2).trans (norm_snd_le v)
  change |v.2.2 - v.2.1 + v.1 / 12| ≤ _
  have h := abs_add_le (v.2.2 - v.2.1) (v.1 / 12)
  rw [abs_div] at h
  norm_num at h
  linarith [abs_sub v.2.2 v.2.1, norm_nonneg v]

end BryantFour.Tip

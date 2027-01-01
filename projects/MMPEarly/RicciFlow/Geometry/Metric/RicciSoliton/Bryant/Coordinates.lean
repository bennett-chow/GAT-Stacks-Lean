/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.TriangularEuler.Basic

/-! # Actual shifted coordinates for the local Bryant profile equation

The standard real triple has the maximum product norm. These maps conjugate
its singular linear part to the already constructed triangular Green block.
-/
noncomputable section
namespace BryantProfile

/-- The singular linear part in the divided profile variables `(a,c,z)`. -/
def linearPart : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) where
  toFun v := (-3 * v.1 / 2 + v.2.1 / 2, -2 * v.2.1 + v.2.2 / 2,
    -2 * v.2.1 + v.2.2 / 2)
  map_add' v w := by ext <;> dsimp <;> ring
  map_smul' c v := by ext <;> dsimp <;> ring
  cont := by fun_prop

/-- The genuine coordinate equivalence to `(w,q,p)`, including its inverse. -/
def coordinates : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) where
  toFun v := (v.2.2 - v.2.1, (4 * v.2.1 - v.2.2) / 3,
    (9 * v.1 + v.2.1 - v.2.2) / 9)
  invFun v := (v.2.2 + v.1 / 9, v.2.1 + v.1 / 3, v.2.1 + 4 * v.1 / 3)
  left_inv v := by ext <;> dsimp <;> ring
  right_inv v := by ext <;> dsimp <;> ring
  map_add' v w := by ext <;> dsimp <;> ring
  map_smul' c v := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The stationary initial value of the divided variables. -/
def initial (k : ℝ) : ℝ × ℝ × ℝ := (k, 3 * k, 12 * k)

/-- The prescribed initial value lies in the kernel of the singular part. -/
theorem linearPart_initial (k : ℝ) : linearPart (initial k) = 0 := by
  ext <;> simp [linearPart, initial] <;> ring

/-- Conjugacy of actual continuous linear maps, not formal derivative symbols. -/
theorem coordinates_linearPart (v : ℝ × ℝ × ℝ) :
    coordinates (linearPart v) = TriangularEuler.linearPart (coordinates v) := by
  ext <;> simp only [coordinates, linearPart, TriangularEuler.linearPart,
    ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] <;> ring

/-- The inverse conjugacy used to reconstruct the original divided equation. -/
theorem linearPart_coordinates_symm (v : ℝ × ℝ × ℝ) :
    linearPart (coordinates.symm v) = coordinates.symm (TriangularEuler.linearPart v) := by
  apply coordinates.injective
  simp only [coordinates_linearPart, ContinuousLinearEquiv.apply_symm_apply]

/-- A genuine derivative equation is transported through the equivalence. -/
theorem hasDerivAt_coordinates {v F : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (hv : HasDerivAt v (s⁻¹ • linearPart (v s) + F s) s) :
    HasDerivAt (fun t => coordinates (v t))
      (s⁻¹ • TriangularEuler.linearPart (coordinates (v s)) + coordinates (F s)) s := by
  have h := coordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hv
  simpa only [ContinuousLinearEquiv.coe_coe, Function.comp_def, map_add, map_smul,
    coordinates_linearPart] using h

/-- Subtracting the stationary initial value transports a genuine source
solution into the homogeneous triangular coordinates. -/
theorem hasDerivAt_coordinates_sub_initial (k : ℝ)
    {u F : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (hu : HasDerivAt u (s⁻¹ • linearPart (u s) + F s) s) :
    HasDerivAt (fun t => coordinates (u t - initial k))
      (s⁻¹ • TriangularEuler.linearPart (coordinates (u s - initial k)) +
        coordinates (F s)) s := by
  apply hasDerivAt_coordinates
  simpa only [map_sub, linearPart_initial, sub_zero] using hu.sub_const (initial k)

/-- Actual reconstruction after adding the stationary initial value. -/
theorem hasDerivAt_initial_add_coordinates_symm (k : ℝ)
    {v F : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (hv : HasDerivAt v (s⁻¹ • TriangularEuler.linearPart (v s) + coordinates (F s)) s) :
    HasDerivAt (fun t => initial k + coordinates.symm (v t))
      (s⁻¹ • linearPart (initial k + coordinates.symm (v s)) + F s) s := by
  have h := (coordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hv).const_add
    (initial k)
  simpa only [ContinuousLinearEquiv.coe_coe, Function.comp_def, map_add, map_smul,
    ContinuousLinearEquiv.symm_apply_apply, linearPart_initial, zero_add,
    linearPart_coordinates_symm] using h

/-- The sharper first inverse row controls the nonlinear denominator. -/
theorem abs_coordinates_symm_fst_le (v : ℝ × ℝ × ℝ) :
    |(coordinates.symm v).1| ≤ 10 * ‖v‖ / 9 := by
  have hw : |v.1| ≤ ‖v‖ := by simpa using norm_fst_le v
  have hp : |v.2.2| ≤ ‖v‖ := by
    simpa using (norm_snd_le v.2).trans (norm_snd_le v)
  change |v.2.2 + v.1 / 9| ≤ _
  calc
    _ ≤ |v.2.2| + |v.1 / 9| := abs_add_le _ _
    _ ≤ _ := by rw [abs_div]; norm_num; linarith

/-- A uniform inverse bound for the canonical maximum norm. -/
theorem norm_coordinates_symm_le (v : ℝ × ℝ × ℝ) :
    ‖coordinates.symm v‖ ≤ 7 * ‖v‖ / 3 := by
  have hw : |v.1| ≤ ‖v‖ := by simpa using norm_fst_le v
  have hq : |v.2.1| ≤ ‖v‖ := by
    simpa using (norm_fst_le v.2).trans (norm_snd_le v)
  have ha := abs_coordinates_symm_fst_le v
  change max |v.2.2 + v.1 / 9| (max |v.2.1 + v.1 / 3|
    |v.2.1 + 4 * v.1 / 3|) ≤ _
  refine max_le (by change |(coordinates.symm v).1| ≤ _; linarith [norm_nonneg v])
    (max_le ?_ ?_)
  · calc
      _ ≤ |v.2.1| + |v.1 / 3| := abs_add_le _ _
      _ ≤ _ := by rw [abs_div]; norm_num; linarith [norm_nonneg v]
  · calc
      _ ≤ |v.2.1| + |4 * v.1 / 3| := abs_add_le _ _
      _ ≤ _ := by rw [abs_div, abs_mul]; norm_num; linarith

end BryantProfile

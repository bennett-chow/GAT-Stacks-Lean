/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.Radial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # The singleton joint level of an explicit five-dimensional Schwarzschild tuple -/

noncomputable section

open Metric Set WithLp

namespace DifferentialGeometry.Schwarzschild

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Direction := sphere (0 : E3) 1

/-- Global bolt-plane, spherical direction and axial product coordinates on
the completed five-dimensional manifold. At the bolt the plane point is zero. -/
structure Point where
  plane : E2
  direction : Direction
  axial : ℝ

@[ext] theorem Point.ext' {x y : Point} (hX : x.plane = y.plane)
    (hω : x.direction = y.direction) (ht : x.axial = y.axial) : x = y := by
  cases x; cases y; congr

def boltPoint (e : Direction) (t : ℝ) : Point := ⟨0,e,t⟩

/-- Smooth Schwarzschild radius in global Cartesian bolt-plane coordinates. -/
def radius (m : ℝ) (x : Point) : ℝ := m + ‖x.plane‖ ^ 2 / (4 * m)

@[simp] theorem radius_bolt (m : ℝ) (e : Direction) (t : ℝ) :
    radius m (boltPoint e t) = m := by simp [radius,boltPoint]

theorem bolt_le_radius {m : ℝ} (hm : 0 < m) (x : Point) : m ≤ radius m x := by
  apply le_add_of_nonneg_right; positivity

theorem radius_eq_bolt_iff {m : ℝ} (hm : 0 < m) (x : Point) :
    radius m x = m ↔ x.plane = 0 := by simp [radius, hm.ne']

/-- The centered harmonic triple in Cartesian bolt coordinates. -/
def tuple (m : ℝ) (e : Direction) (x : Point) : E3 :=
  amplitude m (radius m x) • x.direction.val -
    (m * (1 / 2 - x.axial ^ 2 + primitive m (radius m x))) • e.val

/-- The containing coordinate cylinder used to identify the exact level.
The source geodesic ball of radius 1/4 lies in this cylinder for small mass. -/
def cylinder (m : ℝ) : Set Point := {x | radius m x ≤ 1/2 ∧ |x.axial| ≤ 1/4}

theorem tuple_bolt {m : ℝ} (hm : 0 < m) (e : Direction) (t : ℝ) :
    tuple m e (boltPoint e t) = (m * t ^ 2) • e.val := by
  unfold tuple
  rw [radius_bolt, primitive_bolt hm]
  change (m - m / 2) • e.val - (m * (1 / 2 - t ^ 2 + 0)) • e.val = _
  rw [← sub_smul]
  congr 1
  ring

/-- The actual zero set in the containing cylinder consists of one
bolt point, including all angular identifications at the bolt. -/
theorem tuple_eq_zero_iff_of_mem_cylinder {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (e : Direction) {x : Point} (hx : x ∈ cylinder m) :
    tuple m e x = 0 ↔ x = boltPoint e 0 := by
  constructor
  · intro h
    let r := radius m x
    have hr : m ≤ r := bolt_le_radius hm x
    have hhi : r ≤ 1/2 := hx.1
    have ht := abs_le.mp hx.2
    have hq : 0 < 1 / 2 - x.axial ^ 2 + primitive m r := by
      nlinarith [primitive_nonneg hm hr, mul_nonneg (by linarith : 0 ≤ 1/4 - x.axial)
        (by linarith : 0 ≤ 1/4 + x.axial)]
    have he : amplitude m r • x.direction.val =
        (m * (1/2 - x.axial ^ 2 + primitive m r)) • e.val := sub_eq_zero.mp h
    have hnorm (w : Direction) : ‖w.val‖ = 1 := by simp
    have hp : 0 < amplitude m r := by dsimp [amplitude]; linarith
    have ha := congrArg norm he
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (mul_pos hm hq),
      hnorm, mul_one] at ha
    have hb := mul_le_mul_of_nonneg_left (primitive_le_radius_sub hm hr hhi) hm.le
    dsimp [amplitude] at ha
    have hrt : r = m ∧ x.axial = 0 := by
      have hn : 0 ≤ (1 - m) * (r - m) := mul_nonneg (sub_nonneg.mpr hm1.le) (sub_nonneg.mpr hr)
      have ht0 : 0 ≤ m * x.axial ^ 2 := mul_nonneg hm.le (sq_nonneg _)
      have hzero : (1 - m) * (r - m) + m * x.axial ^ 2 = 0 := by nlinarith only [ha,hb,hn,ht0]
      have hs := (add_eq_zero_iff_of_nonneg hn ht0).mp hzero
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hs.1).resolve_left (sub_pos.mpr hm1).ne'),
        by nlinarith only [(mul_eq_zero.mp hs.2).resolve_left hm.ne']⟩
    have hω : x.direction = e := by
      apply Subtype.ext
      rw [← ha] at he
      exact (smul_right_injective _ hp.ne') he
    exact Point.ext' ((radius_eq_bolt_iff hm x).mp hrt.1) hω hrt.2
  · rintro rfl; simp [tuple_bolt hm]

theorem zero_fiber_eq_singleton {m : ℝ} (hm : 0 < m) (hm1 : m < 1) (e : Direction)
    {D : Set Point} (hp : boltPoint e 0 ∈ D) (hD : D ⊆ cylinder m) :
    {x ∈ D | tuple m e x = 0} = {boltPoint e 0} := by
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun h => (tuple_eq_zero_iff_of_mem_cylinder hm hm1 e (hD h.1)).mp h.2,
    fun h => h ▸ ⟨hp, by simp [tuple_bolt hm]⟩⟩

/-- Every transverse choice into the actual source level identifies the
two opposite axial points. This conclusion is independent of its basepoint. -/
theorem every_product_map_identifies_bolt_pair {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (e : Direction) {D A : Set Point} (hD : D ⊆ cylinder m) (a : ℝ)
    (hplus : boltPoint e a ∈ A) (hminus : boltPoint e (-a) ∈ A)
    (ψ : A → {x : Point // x ∈ D ∧ tuple m e x = 0}) :
    toLp 2 (tuple m e (boltPoint e a), ψ ⟨boltPoint e a,hplus⟩) =
      toLp 2 (tuple m e (boltPoint e (-a)), ψ ⟨boltPoint e (-a),hminus⟩) := by
  have hψ (x : A) : (ψ x).val = boltPoint e 0 :=
    (tuple_eq_zero_iff_of_mem_cylinder hm hm1 e (hD (ψ x).property.1)).mp (ψ x).property.2
  rw [tuple_bolt hm, tuple_bolt hm, neg_sq]
  exact congrArg (fun y => toLp 2 ((m * a ^ 2) • e.val, y))
    (Subtype.ext ((hψ _).trans (hψ _).symm))

end DifferentialGeometry.Schwarzschild

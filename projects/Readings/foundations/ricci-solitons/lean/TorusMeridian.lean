/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Marking the meridian of a flat torus

Choose an oriented Euclidean lattice basis U,V. An ordered pair of
integers gives a lattice vector. The disk angle has period two pi.
The geometric description of axis metrics and their isometries, and
the relation of the asymptotic radii to the normal curvature, are inputs.
-/

open Real

namespace RicciFlow.Geometry.TorusMeridian

def det {R : Type*} [CommRing R] (u v : R × R) : R :=
  u.1 * v.2 - u.2 * v.1

def shift {R : Type*} [CommRing R] (u v : R × R) (j : R) : R × R :=
  (v.1 + j * u.1, v.2 + j * u.2)

def primitive (u : ℤ × ℤ) : Prop := IsCoprime u.1 u.2

variable {u v w : ℤ × ℤ}

-- BEGIN READER complete_basis
theorem complete_basis : primitive u ↔ ∃ v : ℤ × ℤ, det u v = 1 := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨(-b, a), ?_⟩
    simp only [det]
    linear_combination h
  rintro ⟨v, h⟩
  refine ⟨v.2, -v.1, ?_⟩
  unfold det at h
  linear_combination h
-- END READER complete_basis

-- BEGIN READER basis_coordinates
theorem basis_coordinates (h : det u v = 1) (w : ℤ × ℤ) :
    w = (det w v * u.1 + det u w * v.1, det w v * u.2 + det u w * v.2) := by
  unfold det at *
  apply Prod.ext <;> dsimp
  · linear_combination -w.1 * h
  · linear_combination -w.2 * h
-- END READER basis_coordinates

-- BEGIN READER basis_shift
theorem basis_shift (h : det u v = 1) : det u w = 1 ↔ ∃ j, w = shift u v j := by
  constructor
  · intro hw
    refine ⟨det w v, ?_⟩
    simpa only [hw, one_mul, shift, add_comm] using basis_coordinates h w
  rintro ⟨j, rfl⟩
  simp only [det, shift] at *
  linear_combination h
-- END READER basis_shift

noncomputable def point (U V : ℝ × ℝ) (u : ℤ × ℤ) : ℝ × ℝ :=
  (u.1 * U.1 + u.2 * V.1, u.1 * U.2 + u.2 * V.2)

noncomputable def dot (a b : ℝ × ℝ) : ℝ :=
  a.1 * b.1 + a.2 * b.2

noncomputable def length (a : ℝ × ℝ) : ℝ := √(dot a a)

variable (U V : ℝ × ℝ)

-- BEGIN READER lattice_area
theorem lattice_area (h : det u v = 1) :
    det (point U V u) (point U V v) = det U V := by
  unfold det at h
  have he : (u.1 : ℝ) * v.2 - (u.2 : ℝ) * v.1 = 1 := by exact_mod_cast h
  simp only [point, det]
  linear_combination (U.1 * V.2 - U.2 * V.1) * he
-- END READER lattice_area

-- BEGIN READER shift_point
theorem shift_point (u v : ℤ × ℤ) (j : ℤ) :
    point U V (shift u v j) = shift (point U V u) (point U V v) (j : ℝ) := by
  simp only [point, shift, Int.cast_add, Int.cast_mul]
  apply Prod.ext <;> dsimp <;> ring
-- END READER shift_point

variable {a b : ℝ × ℝ}

-- BEGIN READER gram_identity
theorem gram_identity (a b : ℝ × ℝ) :
    dot a a * dot b b = dot a b ^ 2 + det a b ^ 2 := by
  simp only [det, dot]
  ring
-- END READER gram_identity

-- BEGIN READER length_square
theorem length_square (a : ℝ × ℝ) : length a ^ 2 = dot a a := by
  apply Real.sq_sqrt
  simp only [dot]
  nlinarith [sq_nonneg a.1, sq_nonneg a.2]
-- END READER length_square

-- BEGIN READER nonzero_period
theorem nonzero_period (h : 0 < det a b) : 0 < length a := by
  have h₁ := gram_identity a b
  have h₂ : 0 ≤ dot a a := by rw [← length_square]; positivity
  apply Real.sqrt_pos.mpr
  by_contra! bad
  rw [le_antisymm bad h₂, zero_mul] at h₁
  nlinarith [sq_pos_of_pos h, sq_nonneg (dot a b)]
-- END READER nonzero_period

noncomputable def opening (a : ℝ × ℝ) : ℝ := length a / (2 * π)

noncomputable def translation (a b : ℝ × ℝ) (D : ℝ) : ℝ :=
  det a b / (D * length a)

noncomputable def turn (a b : ℝ × ℝ) : ℝ :=
  2 * π * dot a b / dot a a

/-- In the orthonormal frame along and perpendicular to the first lattice vector. -/
def Coordinates (a b : ℝ × ℝ) (D L h ω : ℝ) : Prop :=
  2 * π * L = length a ∧
  L * ω = dot a b / length a ∧
  D * h = det a b / length a

variable {D L h ω : ℝ}

-- BEGIN READER recover_parameters
theorem recover_parameters (orient : 0 < det a b) (hd : 0 < D) :
    Coordinates a b D L h ω ↔
      L = opening a ∧ h = translation a b D ∧ ω = turn a b := by
  have ht := nonzero_period orient
  have hp := Real.pi_pos
  unfold Coordinates opening translation turn
  rw [← length_square]
  constructor
  · rintro ⟨hl, hw, hh⟩
    have eq : L = length a / (2 * π) := by
      rw [eq_div_iff (by positivity)]
      exact (mul_comm _ _).trans hl
    refine ⟨eq, ?_, ?_⟩
    · field_simp at hh ⊢
      linarith
    rw [eq] at hw
    field_simp at hw ⊢
    linarith
  rintro ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
-- END READER recover_parameters

-- BEGIN READER positive_lengths
theorem positive_lengths (orient : 0 < det a b) (hd : 0 < D) :
    0 < opening a ∧ 0 < translation a b D := by
  have h := nonzero_period orient
  unfold opening translation
  constructor <;> positivity
-- END READER positive_lengths

-- BEGIN READER independent_turn
theorem independent_turn (orient : 0 < det a b) (j : ℤ) (D : ℝ) :
    translation a (shift a b (j : ℝ)) D = translation a b D ∧
    turn a (shift a b (j : ℝ)) = turn a b + 2 * π * j := by
  have ht : 0 < dot a a := by rw [← length_square]; exact sq_pos_of_pos (nonzero_period orient)
  constructor
  · have hd : det a (shift a b (j : ℝ)) = det a b := by
      simp only [det, shift]
      ring
    simp only [translation, hd]
  have he : dot a (shift a b (j : ℝ)) = dot a b + j * dot a a := by
    simp only [dot, shift]
    ring
  unfold turn
  rw [he]
  field_simp
-- END READER independent_turn

-- BEGIN READER marked_lattice
theorem marked_lattice (orient : 0 < det U V) (hu : primitive u) (hd : 0 < D) :
    ∃ L h ω : ℝ, 0 < L ∧ 0 < h ∧
      ∀ w : ℤ × ℤ, det u w = 1 → ∃ j : ℤ,
        Coordinates (point U V u) (point U V w) D L h (ω + 2 * π * j) := by
  obtain ⟨v, hv⟩ := complete_basis.mp hu
  have hor : 0 < det (point U V u) (point U V v) := by
    rw [lattice_area U V hv]
    exact orient
  obtain ⟨hl, hh⟩ := positive_lengths hor hd
  refine ⟨_, _, turn (point U V u) (point U V v), hl, hh, ?_⟩
  intro w hw
  have how : 0 < det (point U V u) (point U V w) := by
    rw [lattice_area U V hw]
    exact orient
  obtain ⟨j, hj⟩ := (basis_shift hv).mp hw
  refine ⟨j, (recover_parameters how hd).mpr ?_⟩
  rw [hj, shift_point]
  obtain ⟨ht, hw'⟩ := independent_turn hor j D
  exact ⟨rfl, ht.symm, hw'.symm⟩
-- END READER marked_lattice

-- BEGIN READER primitive_series
theorem primitive_series (j : ℤ) : primitive (1, j) := by
  exact complete_basis.mpr ⟨(0, 1), by simp [det]⟩
-- END READER primitive_series

-- BEGIN READER unbounded_openings
theorem unbounded_openings (orient : 0 < det U V) (C : ℝ) :
    ∃ u : ℤ × ℤ, primitive u ∧ C < opening (point U V u) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * π * |C| * length U / det U V)
  have h := (div_lt_iff₀ orient).mp hj
  have hU := nonzero_period orient
  let b := point U V (1, (j : ℤ))
  have area : det U b = j * det U V := by
    simp only [b, point, det, Int.cast_one, Int.cast_natCast]
    ring
  have lower : j * det U V ≤ length U * length b := by
    have hb : 0 ≤ length b := Real.sqrt_nonneg _
    have prod : (length U * length b) ^ 2 = dot U b ^ 2 + (j * det U V) ^ 2 := by
      rw [mul_pow, length_square, length_square, gram_identity, area]
    nlinarith [sq_nonneg (dot U b), mul_nonneg hU.le hb]
  refine ⟨(1, j), primitive_series _, (le_abs_self C).trans_lt ?_⟩
  change |C| < length b / (2 * π)
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ hU.le
  linarith [h.trans_le lower]
-- END READER unbounded_openings

end RicciFlow.Geometry.TorusMeridian

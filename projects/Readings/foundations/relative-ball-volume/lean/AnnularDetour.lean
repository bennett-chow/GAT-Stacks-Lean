/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Restricted and ambient distances in a Euclidean annulus

A continuous path outside a closed disk that goes between opposite real marks
has a mark on the imaginary axis. The two chords to this mark bound its actual
extended length from below. A vertical chord near one outer mark stays inside
the same annulus and has exactly its ordinary Euclidean length.
-/

noncomputable section

open Metric Set
open scoped ENNReal NNReal

namespace RicciFlow.AnnularDetour

private theorem norm_axis_sq (z : ℂ) (hz : z.re = 0) (a : ℝ) :
    ‖z - (a : ℂ)‖ ^ 2 = a ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [hz, pow_two]

/-- The length of any path joining opposite unit marks while avoiding the
open disk of radius `b` is at least twice the hypotenuse at a crossing. -/
theorem annular_path_length_lower {b : ℝ} (hb : 0 ≤ b) (c : ℝ → ℂ)
    (hc : ContinuousOn c (Icc 0 1)) (h0 : c 0 = -1) (h1 : c 1 = 1)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, b ≤ ‖c t‖) :
    ENNReal.ofReal (2 * Real.sqrt (1 + b ^ 2)) ≤ eVariationOn c (Icc 0 1) := by
  have hc' := Complex.continuous_re.comp_continuousOn hc
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hc'
    (show 0 ∈ Icc _ _ from by simp [h0, h1])
  change (c t).re = 0 at ht0
  have hsq := sq_le_sq₀ hb (norm_nonneg (c t)) |>.2 (havoid t ht)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ht0] at hsq
  have hside (a : ℝ) (ha : a ^ 2 = 1) : Real.sqrt (1 + b ^ 2) ≤ ‖c t - (a : ℂ)‖ := by
    apply (Real.sqrt_le_iff).2 ⟨norm_nonneg _, ?_⟩
    rw [norm_axis_sq _ ht0, ha]
    nlinarith
  have hl := hside (-1) (by norm_num)
  have hr := hside 1 (by norm_num)
  have hleft : ENNReal.ofReal (Real.sqrt (1 + b ^ 2)) ≤ edist (c t) (c 0) := by
    rw [edist_dist, dist_eq_norm, h0]
    exact ENNReal.ofReal_le_ofReal (by simpa using hl)
  have hright : ENNReal.ofReal (Real.sqrt (1 + b ^ 2)) ≤ edist (c t) (c 1) := by
    rw [edist_dist, dist_eq_norm, h1]
    exact ENNReal.ofReal_le_ofReal (by simpa using hr)
  have hsplit := eVariationOn.Icc_add_Icc (s := (univ : Set ℝ)) c ht.1 ht.2 (mem_univ t)
  simp only [univ_inter] at hsplit
  rw [two_mul, ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ← hsplit]
  exact add_le_add (hleft.trans (eVariationOn.edist_le c (right_mem_Icc.2 ht.1)
    (left_mem_Icc.2 ht.1))) (hright.trans (eVariationOn.edist_le c (left_mem_Icc.2 ht.2)
    (right_mem_Icc.2 ht.2)))

/-- In the pictured annulus, ambient distance is two and the length of every
annular path between the two marks is at least five halves. -/
theorem opposite_marks_gap (c : ℝ → ℂ) (hc : ContinuousOn c (Icc 0 1))
    (h0 : c 0 = -1) (h1 : c 1 = 1)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, 3 / 4 ≤ ‖c t‖) :
    dist (c 0) (c 1) = 2 ∧ ENNReal.ofReal (5 / 2) ≤ eVariationOn c (Icc 0 1) := by
  have h := annular_path_length_lower (by norm_num : (0 : ℝ) ≤ 3 / 4) c hc h0 h1 havoid
  have hsqrt : Real.sqrt (1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  rw [hsqrt] at h
  refine ⟨?_, by convert! h using 1; norm_num⟩
  rw [h0, h1, dist_eq_norm]
  norm_num

/-- The local chord from `1-i/8` to `1+i/8`. -/
def localChord (t : ℝ) : ℂ := 1 + (((2 * t - 1) / 8 : ℝ) : ℂ) * Complex.I

/-- All marks on the vertical chord are in the open annulus, and distances
along the chord change exactly at speed one quarter. -/
theorem local_chord_geometry :
    (∀ t ∈ Icc (0 : ℝ) 1, 3 / 4 < ‖localChord t‖ ∧ ‖localChord t‖ < 5 / 4) ∧
    ∀ s t : ℝ, dist (localChord s) (localChord t) = (1 / 4 : ℝ) * dist s t := by
  constructor
  · intro t ht
    have hval : ‖localChord t‖ ^ 2 = 1 + ((2 * t - 1) / 8) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [localChord, pow_two]
    have hbound : |(2 * t - 1) / 8| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hupper := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.2 hbound
    rw [sq_abs] at hupper
    constructor <;> nlinarith [norm_nonneg (localChord t), sq_nonneg ((2 * t - 1) / 8)]
  · intro s t
    have heq : localChord s - localChord t = (((s - t) / 4 : ℝ) : ℂ) * Complex.I := by
      unfold localChord
      push_cast
      ring
    rw [dist_eq_norm, heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), Real.dist_eq]
    ring

/-- The same annulus contains a chord whose Euclidean length is exactly its
endpoint distance. Both are one quarter in the figure. -/
theorem local_chord_length : eVariationOn localChord (Icc 0 1) = ENNReal.ofReal (1 / 4) := by
  have hlip : LipschitzWith (1 / 4 : ℝ≥0) localChord := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [local_chord_geometry.2]
    norm_num
  have hu := hlip.lipschitzOnWith.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1)
    (Set.mapsTo_univ id (Icc 0 1))
  have hlo := eVariationOn.edist_le localChord (left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1))
    (right_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1))
  rw [edist_dist, local_chord_geometry.2, Real.dist_eq] at hlo
  apply le_antisymm
  · simpa [eVariationOn_id_Icc] using hu
  · norm_num at hlo ⊢
    exact hlo

/-- A minimizing segment joining two points in the radius-`r` ball lies in
the radius-`3r` ball: the triangle inequality controls every intermediate mark. -/
theorem minimizing_segment_in_buffer {X : Type*} [PseudoMetricSpace X] {q a b z : X} {r : ℝ}
    (ha : dist q a < r) (hb : dist q b < r)
    (hz : dist a z + dist z b = dist a b) : dist q z < 3 * r := by
  have hab := dist_triangle a q b
  have hqz := dist_triangle q a z
  rw [dist_comm a q] at hab
  linarith [dist_nonneg (x := z) (y := b)]

end RicciFlow.AnnularDetour

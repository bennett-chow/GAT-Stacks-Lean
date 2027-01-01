/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Euclidean image outer volume under a matrix change of coordinates. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry

/-- The Euclidean-valued map corresponding to an ordered family of scalar functions. -/
def euclideanTuple {X : Type*} {k : ℕ} (u : Fin k → X → ℝ) (x : X) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun a => u a x)

/-- Euclidean volume of an arbitrary image equals ordinary product Lebesgue
outer measure of the corresponding coordinate image. -/
theorem volume_image_euclideanTuple_eq_pi {X : Type*} {k : ℕ} (u : Fin k → X → ℝ) (S : Set X) :
    volume (euclideanTuple u '' S) = volume ((fun x a => u a x) '' S) := by
  let e := (MeasurableEquiv.toLp 2 (Fin k → ℝ))
  have he := e.measurableEmbedding
  have hm : Measure.map e volume = volume := (PiLp.volume_preserving_toLp (Fin k)).map_eq
  have hs : euclideanTuple u '' S = e '' ((fun x a => u a x) '' S) := by
    rw [image_image]
    rfl
  rw [hs, ← hm, he.map_apply, e.injective.preimage_image]

/-- Equation (4.17) for the Euclidean image of every subset. The outer
measure identity needs no measurability assumption on the input subset. -/
theorem volume_image_euclideanTuple_matrix_rows {X : Type*} {k : ℕ}
    (u : Fin k → X → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (S : Set X) :
    volume (euclideanTuple (fun i x => ∑ a, A i a * u a x) '' S) =
      ENNReal.ofReal |A.det| * volume (euclideanTuple u '' S) := by
  rw [volume_image_euclideanTuple_eq_pi, volume_image_euclideanTuple_eq_pi]
  have hset : (fun x i => ∑ a, A i a * u a x) '' S =
      (Matrix.toLin' A) '' ((fun x a => u a x) '' S) := by
    rw [image_image]
    rfl
  rw [hset, Measure.addHaar_image_linearMap, LinearMap.det_toLin']

/-- Componentwise radial variation by at most R places the coordinate image in
a cube of side 2R. In particular this is valid in rank zero. -/
theorem volume_image_euclideanTuple_le_of_coord_bound {X : Type*} {k : ℕ}
    (u : Fin k → X → ℝ) (S : Set X) (c : Fin k → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x ∈ S, ∀ a, |u a x - c a| ≤ R) :
    volume (euclideanTuple u '' S) ≤ ENNReal.ofReal ((2 * R) ^ k) := by
  rw [volume_image_euclideanTuple_eq_pi]
  have hsub : ((fun x a => u a x) '' S) ⊆ Metric.closedBall c R := by
    rintro _ ⟨x, hx, rfl⟩
    apply (dist_pi_le_iff hR).2
    intro a
    exact h x hx a
  simpa only [Real.volume_pi_closedBall _ hR, Fintype.card_fin] using
    measure_mono (μ := volume) hsub

end DifferentialGeometry

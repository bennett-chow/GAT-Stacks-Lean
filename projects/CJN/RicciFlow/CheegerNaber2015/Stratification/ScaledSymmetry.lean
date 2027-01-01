/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.ScaleBallMaps

/-! Invariance of the symmetry and axis-exclusion tests under change of length unit. -/

noncomputable section

open Set
open scoped NNReal

universe u

namespace Metric

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]

/-- The model may be dilated about its vertex, so (7.1) has the same tolerance in both metrics. -/
theorem isQuantitativelySymmetric_of_similarity {c : ℝ} (hc : 0 < c) (e : X ≃ Y)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y) {p : X} {r s : ℝ≥0} (hs : (s : ℝ) = c * r)
    {k : ℕ} {ψ : ℝ} (h : IsQuantitativelySymmetric k ψ s (e p)) :
    IsQuantitativelySymmetric k ψ r p := by
  obtain ⟨Z, mZ, cZ, hh⟩ := h
  refine ⟨Z, mZ, cZ, ?_⟩
  let f := SplitCone.dilationEquiv k Z c hc
  have hf : f (SplitCone.vertex : SplitCone k Z) = SplitCone.vertex := SplitCone.dilate_vertex _ _
  have hdist := ghDistClosedBalls_eq_of_similarities hc e f he
    (SplitCone.dist_dilate c hc) p SplitCone.vertex r s hs
  rw [hf] at hdist
  rw [hdist, hs] at hh
  exact (mul_lt_mul_iff_right₀ hc).mp (hh.trans_eq (by ring))

omit [ProperSpace X] [ProperSpace Y] in
/-- The axis-exclusion condition rescales by the same factor as distance. -/
theorem SplitCone.scaled_axis_separation {k : ℕ} {A : Type*} [MetricSpace A]
    {p q : X} {r L τ c : ℝ} (hc : 0 < c) (e : X ≃ Y)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y) {S : ℝ} (hS : S = c * L)
    (hcτ : c * r = 1) (F : closedBall (SplitCone.vertex : SplitCone k A) L → closedBall p L)
    (hoff : ∀ a (ha : axis a ∈ closedBall (vertex : SplitCone k A) L),
      τ * r ≤ dist (F ⟨axis a, ha⟩).val q)
    (a : EuclideanSpace ℝ (Fin k)) (ha : axis a ∈ closedBall (vertex : SplitCone k A) S) :
    let f := dilationEquiv k A c hc
    let U := closedBallSimilarityAt f hc (dist_dilate c hc) (dilate_vertex c hc) hS
    let V := closedBallSimilarityAt e hc he (rfl : e p = e p) hS
    τ ≤ dist ((V ∘ F ∘ U.symm) ⟨axis a, ha⟩).val (e q) := by
  let U := closedBallSimilarityAt (dilationEquiv k A c hc) hc (dist_dilate c hc)
    (dilate_vertex c hc) hS
  let y := U.symm ⟨axis a, ha⟩
  have hy : y.val = axis (c⁻¹ • a) := dilationEquiv_symm_axis c hc a
  have hm : axis (c⁻¹ • a) ∈ closedBall (vertex : SplitCone k A) L := hy ▸ y.property
  have hya : y = ⟨axis (c⁻¹ • a), hm⟩ := Subtype.ext hy
  change τ ≤ dist (e (F y).val) (e q)
  rw [he, hya]
  calc
    τ = c * (τ * r) := by rw [mul_left_comm, hcτ, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hoff _ hm) hc.le

end Metric

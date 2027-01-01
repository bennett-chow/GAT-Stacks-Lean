/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.BasedConeSplitting
import RicciFlow.CheegerNaber2015.Stratification.ConeSplittingAtScale

/-! Restricting, rescaling, and testing the based cone charts used in iterated cone splitting. -/

noncomputable section

open Set GromovHausdorff
open scoped NNReal

universe u

namespace Metric

variable {M X : Type u} [MetricSpace M] [MetricSpace X] {k : ℕ} {p : M} {ε ψ : ℝ}
  {R S : ℝ≥0}

theorem HasBasedConeChart.mono (h : HasBasedConeChart k ε R p) (hε : ε ≤ ψ) :
    HasBasedConeChart k ψ R p := by
  obtain ⟨Z, mZ, cZ, f, hf⟩ := h
  exact ⟨Z, mZ, cZ, f, hf.mono (mul_le_mul_of_nonneg_right hε R.property)⟩

/-- Restrict a based cone chart to a buffered interior observation ball in the same units. -/
theorem HasBasedConeChart.restrict (h : HasBasedConeChart k ε R p) (hε : 0 ≤ ε)
    (hS : (S : ℝ) + 3 * (ε * R) ≤ R) (hsmall : 3 * (ε * R) ≤ S)
    (hψ : 15 * (ε * R) ≤ ψ * S) : HasBasedConeChart k ψ S p := by
  obtain ⟨Z, mZ, cZ, f, hf⟩ := h
  have he := mul_nonneg hε R.property
  let C := BallCorrespondence.ofBallMap R.property he f hf.center hf.distortion hf.dense
  obtain ⟨g, hg⟩ := C.exists_based_ballMap S.property
    ((le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) he)).trans hS) hsmall hS
    (fun x => ⟨SplitCone.coneDilations.radialPath x, SplitCone.coneDilations.dist_radialPath x⟩)
  exact ⟨Z, mZ, cZ, g, hg.mono ((by ring : 5 * (3 * (ε * (R : ℝ))) = 15 * (ε * R)).le.trans hψ)⟩

/-- A cone chart directly controls the compact GH distance in equation (7.1). -/
theorem HasBasedConeChart.isQuantitativelySymmetric [ProperSpace M] (h : HasBasedConeChart k ε R p)
    (hr : 0 < R) (hψ : 3 * ε / 2 < ψ) : IsQuantitativelySymmetric k ψ R p := by
  obtain ⟨Z, mZ, cZ, f, hf⟩ := h
  let o : SplitCone k Z := SplitCone.vertex
  let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self R.property⟩⟩
  let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self R.property⟩⟩
  have H : ghDist (closedBall o R) (closedBall p R) ≤ 0 + (ε * R) / 2 + ε * R := by
    apply ghDist_le_of_approx_subsets (s := univ) (fun x => f x.val)
    · intro x
      exact ⟨x, mem_univ _, by simp⟩
    · intro y
      obtain ⟨x, hx⟩ := hf.dense y
      exact ⟨⟨x, mem_univ _⟩, (dist_comm y (f x)).trans_le hx⟩
    · intro x y
      change |dist x.val y.val - dist (f x.val) (f y.val)| ≤ ε * R
      rw [abs_sub_comm]
      exact hf.distortion _ _
  refine ⟨Z, mZ, cZ, ?_⟩
  rw [ghDistClosedBalls_comm]
  exact H.trans_lt (by linarith [mul_lt_mul_of_pos_right hψ (show (0 : ℝ) < R from hr)])

/-- Transport an entire cone chart by a similarity, preserving its dimensionless tolerance. -/
theorem HasBasedConeChart.map_similarity (h : HasBasedConeChart k ε R p) {c : ℝ}
    (hc : 0 < c) (e : M ≃ X) (he : ∀ x y, dist (e x) (e y) = c * dist x y)
    (hS : (S : ℝ) = c * R) : HasBasedConeChart k ε S (e p) := by
  obtain ⟨Z, mZ, cZ, f, hf⟩ := h
  let g := SplitCone.dilationEquiv k Z c hc
  have H := hf.scale (p' := (SplitCone.vertex : SplitCone k Z)) _ g e hc
    (SplitCone.dist_dilate c hc) he (SplitCone.dilate_vertex _ _) rfl hS
  have heq : c * (ε * R) = ε * S := by rw [hS]; ring
  rw [heq] at H
  exact ⟨Z, mZ, cZ, _, H⟩

end Metric

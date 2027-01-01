/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.HausdorffIntersection
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reifenberg subspace families on the unit ball

This is the positive-radius reading of Chow--Jiang--Naber, Chapter 6,
`def 6.2 05022025`, working book v11 and later. Only the original data and
hypotheses are bundled: a Lipschitz stopping scale, finite-dimensional affine
planes meeting their source balls, and the stated large-window coherence.
No approximating manifold or conclusion of the construction is included.
-/
open Set Metric
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original subspace-family hypotheses. Plane radii are positive, while
the stopping scale can vanish. All source-domain restrictions are retained. -/
structure IsReifenbergSubspaceFamily (k : ℕ) (δ : ℝ≥0) (c : E → ℝ)
    (L : E → ℝ → AffineSubspace ℝ E) : Prop where
  cutoff_lipschitz : LipschitzOnWith 10 c (ball 0 1)
  cutoff_bounds : ∀ x ∈ ball (0 : E) 1, c x ∈ Ico 0 2
  dimension : ∀ x ∈ ball (0 : E) 1, ∀ r, 0 < r → c x ≤ r → r ≤ 2 →
    FiniteDimensional ℝ (L x r).direction ∧ Module.finrank ℝ (L x r).direction = k
  intersects : ∀ x ∈ ball (0 : E) 1, ∀ r, 0 < r → c x ≤ r → r ≤ 2 →
    ((L x r : Set E) ∩ ball x r).Nonempty
  coherent : ∀ x ∈ ball (0 : E) 1, ∀ r, 0 < r → c x ≤ r →
    ∀ y₁ ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 1,
    ∀ y₂ ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 1, ∀ s₁ s₂,
      max (c y₁) (r / (10 : ℝ) ^ 13) < s₁ → s₁ < min ((10 : ℝ) ^ 13 * r) 2 →
      max (c y₂) (r / (10 : ℝ) ^ 13) < s₂ → s₂ < min ((10 : ℝ) ^ 13 * r) 2 →
      hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball x ((10 : ℝ) ^ 13 * r))
        ((L y₂ s₂ : Set E) ∩ ball x ((10 : ℝ) ^ 13 * r)) ≤ ENNReal.ofReal ((δ : ℝ) * r)

/-- A genuine flat model in every dimension: the constant plane P with
stopping scale twice the distance to P. Its zero set is the plane itself. -/
theorem Submodule.isReifenbergSubspaceFamily [FiniteDimensional ℝ E] (P : Submodule ℝ E) :
    IsReifenbergSubspaceFamily (Module.finrank ℝ P) 0
      (fun x => 2 * infDist x (P : Set E)) (fun _ _ => P.toAffineSubspace) := by
  constructor
  · have hL : LipschitzWith 10 (fun x => 2 * infDist x (P : Set E)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have h := (lipschitz_infDist_pt (P : Set E)).dist_le_mul x y
      rw [Real.dist_eq] at h ⊢
      rw [← mul_sub, abs_mul]
      norm_num at h ⊢
      nlinarith [dist_nonneg (x := x) (y := y)]
    exact hL.lipschitzOnWith
  · intro x hx
    refine ⟨mul_nonneg (by norm_num) infDist_nonneg, ?_⟩
    have h := infDist_le_dist_of_mem (x := x) (P.zero_mem : (0 : E) ∈ P)
    have hx' : dist x 0 < 1 := hx
    linarith
  · intro x hx r hr hcr hr2
    refine ⟨inferInstance, ?_⟩
    change Module.finrank ℝ P.toAffineSubspace.direction = Module.finrank ℝ P
    rw [Submodule.toAffineSubspace_direction]
  · intro x hx r hr hcr hr2
    obtain ⟨y, hy, he⟩ := P.closed_of_finiteDimensional.exists_infDist_eq_dist
      ⟨0, P.zero_mem⟩ x
    refine ⟨y, hy, ?_⟩
    rw [mem_ball, dist_comm, ← he]
    linarith
  · intro x hx r hr hcr y₁ hy₁ y₂ hy₂ s₁ s₂ hs₁ hs₁' hs₂ hs₂'
    simp

namespace IsReifenbergSubspaceFamily
variable {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- The replacement for the potentially inadmissible seed scale 1. -/
theorem seed_scale_properties :
    1 ≤ (c 0 + 2) / 2 ∧ c 0 < (c 0 + 2) / 2 ∧ (c 0 + 2) / 2 < 2 ∧
      ((L 0 ((c 0 + 2) / 2) : Set E) ∩ ball 0 ((c 0 + 2) / 2)).Nonempty := by
  have hc := hF.cutoff_bounds 0 (mem_ball_self (by norm_num))
  refine ⟨by linarith [hc.1], by linarith [hc.2], by linarith [hc.2], ?_⟩
  exact hF.intersects 0 (mem_ball_self (by norm_num)) _
    (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.2])

/-- Coherence improves the crude 1000r source intersection to a 2r intersection
near an admissible chosen center. This supplies the actual inner margin for
small extended-plane queries. -/
theorem scaled_plane_intersects {x y : E} {r : ℝ}
    (hδ : (δ : ℝ) ≤ 1 / 4) (hy : y ∈ ball (0 : E) 1)
    (hr : 0 < r) (hcr : c y ≤ r) (hrsmall : r < 1 / 1000)
    (hxy : dist x y ≤ r / 250) :
    ((L y (1000 * r) : Set E) ∩ ball x (2 * r)).Nonempty := by
  have hwin : y ∈ ball y ((10 : ℝ) ^ 13 * r) ∩ ball 0 1 :=
    ⟨mem_ball_self (by positivity), hy⟩
  have hH := hF.coherent y hy r hr hcr y hwin y hwin (3 * r / 2) (1000 * r)
    (by apply max_lt <;> norm_num <;> linarith)
    (by apply lt_min <;> norm_num <;> linarith)
    (by apply max_lt <;> norm_num <;> linarith)
    (by apply lt_min <;> norm_num <;> linarith)
  obtain ⟨a, haL, har⟩ := hF.intersects y hy (3 * r / 2)
    (by positivity) (by linarith) (by linarith)
  have hS : (((L y (3 * r / 2) : Set E) ∩ ball y ((10 : ℝ) ^ 13 * r)) ∩
      ball y (3 * r / 2)).Nonempty :=
    ⟨a, ⟨haL, ball_subset_ball (by norm_num; linarith) har⟩, har⟩
  obtain ⟨z, hz, hzr⟩ := nonempty_inter_ball_of_hausdorffEDist_le
    (mul_nonneg δ.coe_nonneg hr.le) hS hH
  refine ⟨z, hz.1, ?_⟩
  have hz' : dist z y < 3 * r / 2 + (δ : ℝ) * r := hzr
  have hδr := mul_le_mul_of_nonneg_right hδ hr.le
  have ht := dist_triangle z y x
  rw [dist_comm y x] at ht
  change dist z x < 2 * r
  linarith

end IsReifenbergSubspaceFamily

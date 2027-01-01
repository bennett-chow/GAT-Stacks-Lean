/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.LocalScalarProducts
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarProductAffinity

/-! # The metric identities of a coordinate with a distance-preserving product map -/

noncomputable section

open Set Metric WithLp

namespace Metric

/-- The exact squared product distance on a local domain implies every
scalar-coordinate identity needed for first variation. The transverse
space may be a nonseparated metric ultralimit. -/
theorem isScalarProductCoordinateOn_of_dist_sq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {v : X → ℝ} {U : Set X} (π : U → Y)
    (hd : ∀ x y : U, dist x.val y.val ^ 2 = (v x.val - v y.val) ^ 2 + dist (π x) (π y) ^ 2) :
    IsScalarProductCoordinateOn v U := by
  let F (x : U) := toLp 2 (v x.val, π x)
  have hF (x y : U) : dist (F x) (F y) = dist x.val y.val := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [prod_dist_sq_eq_of_L2, hd]
    simp [F, Real.dist_eq]
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [NNReal.coe_one, one_mul]
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [Real.dist_eq, sq_abs, hd ⟨x,hx⟩ ⟨y,hy⟩]
    linarith only [sq_nonneg (dist (π ⟨x,hx⟩) (π ⟨y,hy⟩))]
  · intro x hx c hc y hy h1 h2
    have he := scalar_affine_sq_le_product_distances
      (F ⟨x,hx⟩) (F ⟨c,hc⟩) (F ⟨y,hy⟩) (t := 1/2) (by norm_num) (by norm_num)
    rw [hF, hF, hF] at he
    change (v c - ((1 - 1 / 2) * v x + 1 / 2 * v y)) ^ 2 ≤
      (1 - 1 / 2) * dist x c ^ 2 + 1 / 2 * dist c y ^ 2 -
      1 / 2 * (1 - 1 / 2) * dist x y ^ 2 at he
    rw [← h1, h2] at he
    have hh : v c - ((1 - 1 / 2) * v x + 1 / 2 * v y) = 0 := by nlinarith
    linarith
  · intro x hx y hy z hz hc
    have h1 := hd ⟨x,hx⟩ ⟨y,hy⟩
    have h2 := hd ⟨x,hx⟩ ⟨z,hz⟩
    have h3 := hd ⟨y,hy⟩ ⟨z,hz⟩
    change dist y z ^ 2 = _ at h3
    rw [hc, sq_abs] at h3
    have hz' : dist (π ⟨y,hy⟩) (π ⟨z,hz⟩) = 0 := by
      dsimp only at h3
      nlinarith
    rw [PseudoMetricSpace.dist_eq_of_dist_zero _ hz'] at h1
    dsimp only at h1 h2
    linarith

end Metric

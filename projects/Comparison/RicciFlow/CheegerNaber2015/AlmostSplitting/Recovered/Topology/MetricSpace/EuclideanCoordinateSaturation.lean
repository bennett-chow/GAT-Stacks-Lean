/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Sharp Euclidean coordinate bounds separate the other product coordinates. -/
noncomputable section
open scoped NNReal BigOperators

/-- If one coordinate saturates a unit Euclidean Lipschitz estimate, every
other coordinate agrees at the two points. -/
theorem LipschitzWith.coordinate_eq_of_dist_saturated
    {Z ι : Type*} [PseudoMetricSpace Z] [Fintype ι]
    {V : Z → EuclideanSpace ℝ ι} (hV : LipschitzWith 1 V)
    {x y : Z} {j l : ι} (hjl : j ≠ l)
    (hsat : dist (V x j) (V y j) = dist x y) : V x l = V y l := by
  classical
  have hsum : dist (V x j) (V y j) ^ 2 + dist (V x l) (V y l) ^ 2 ≤
      ∑ a, dist (V x a) (V y a) ^ 2 := by
    calc
      _ = ∑ a ∈ ({j, l} : Finset ι), dist (V x a) (V y a) ^ 2 := by
        simp [hjl]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have hle : dist (V x) (V y) ≤ dist x y := by
    simpa only [NNReal.coe_one, one_mul] using hV.dist_le_mul x y
  have hs := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle
  rw [EuclideanSpace.dist_sq_eq] at hs
  rw [hsat] at hsum
  have hz : dist (V x l) (V y l) = 0 := by nlinarith [dist_nonneg (x := V x l) (y := V y l)]
  exact dist_eq_zero.mp hz

/-- In an actual real-product splitting whose first coordinate is one entry
of a unit-Lipschitz Euclidean map, all other entries are constant on its lines. -/
theorem LipschitzWith.coordinate_constant_on_product_lines
    {Z Y ι : Type*} [MetricSpace Z] [MetricSpace Y] [Fintype ι]
    {V : Z → EuclideanSpace ℝ ι} (hV : LipschitzWith 1 V)
    (e : Z ≃ᵢ WithLp 2 (ℝ × Y)) {j l : ι} (hjl : j ≠ l)
    (he : ∀ z, (e z).fst = V z j) (s t : ℝ) (y : Y) :
    V (e.symm (WithLp.toLp 2 (s, y))) l =
      V (e.symm (WithLp.toLp 2 (t, y))) l := by
  apply hV.coordinate_eq_of_dist_saturated hjl
  have hs : V (e.symm (WithLp.toLp 2 (s, y))) j = s := by
    simpa using (he (e.symm (WithLp.toLp 2 (s, y)))).symm
  have ht : V (e.symm (WithLp.toLp 2 (t, y))) j = t := by
    simpa using (he (e.symm (WithLp.toLp 2 (t, y)))).symm
  rw [hs, ht, e.symm.dist_eq]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [WithLp.prod_dist_sq_eq_of_L2]
  simp

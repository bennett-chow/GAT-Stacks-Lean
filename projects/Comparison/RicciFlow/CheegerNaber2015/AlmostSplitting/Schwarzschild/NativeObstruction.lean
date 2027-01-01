/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.AxialDistance
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.Completeness
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.VolumeEnergy

/-! # The actual geodesic distortion of every map into the prescribed joint fiber -/

noncomputable section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.Schwarzschild

/-- The joint zero fiber on the original geodesic ball of radius 1/4. -/
def sourceLevel {m : ℝ} (hm : 0 < m) (e : Direction) : Set chartDomain :=
  {z ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1 / 4) | cartTuple m e z = 0}

/-- Every product map with first coordinate the actual centered tuple and
second coordinate in the original joint level has distance distortion ≥1/8.
The metric, source ball, and two distances in this theorem are native. -/
theorem every_original_fiber_map_has_distortion {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4)
    (e : Direction)
    (ψ : riemannianBallOf (metric m hm) (boltLine e 0) (1 / 8) → sourceLevel hm e) :
    ∃ x y : riemannianBallOf (metric m hm) (boltLine e 0) (1 / 8),
      (1 / 8 : ℝ) ≤ |(riemannianEDistOf (metric m hm) x.val y.val).toReal -
        dist (WithLp.toLp 2 (cartTuple m e x.val,ψ x))
          (WithLp.toLp 2 (cartTuple m e y.val,ψ y))| := by
  let a : ℝ := 1 / 16
  have hx : boltLine e a ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1 / 8) := by
    change riemannianEDistOf _ _ _ < ENNReal.ofReal (1 / 8)
    rw [boltLine_riemannianEDist]; norm_num [a,ENNReal.ofReal_lt_ofReal_iff_of_nonneg]
  have hy : boltLine e (-a) ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1 / 8) := by
    change riemannianEDistOf _ _ _ < ENNReal.ofReal (1 / 8)
    rw [boltLine_riemannianEDist]; norm_num [a,ENNReal.ofReal_lt_ofReal_iff_of_nonneg]
  let x := (⟨boltLine e a,hx⟩ : riemannianBallOf (metric m hm) (boltLine e 0) (1 / 8))
  let y := (⟨boltLine e (-a),hy⟩ : riemannianBallOf (metric m hm) (boltLine e 0) (1 / 8))
  have hl (q : sourceLevel hm e) : q.val = boltLine e 0 := by
    have h := q.property
    change q.val ∈ {z ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1 / 4) |
      cartTuple m e z = 0} at h
    rw [zero_fiber_on_riemannian_ball hm hm₁ e] at h
    exact h
  have he : ψ x = ψ y := Subtype.ext ((hl _).trans (hl _).symm)
  have hu : cartTuple m e x.val = cartTuple m e y.val := by simp [x,y,boltLine,cartTuple_bolt hm]
  refine ⟨x,y,?_⟩
  rw [hu,he,dist_self,sub_zero]
  change 1 / 8 ≤ |(riemannianEDistOf _ (boltLine e a) (boltLine e (-a))).toReal|
  rw [boltLine_riemannianEDist,ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num [a]

end DifferentialGeometry.Schwarzschild

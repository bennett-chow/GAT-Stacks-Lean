/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.RicciFlat
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.Splitting

/-! # A centered complete Ricci-flat obstruction to the prescribed original joint fiber -/

noncomputable section

open Manifold Set DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold

namespace DifferentialGeometry.Schwarzschild

def firstDirection : Direction := ⟨EuclideanSpace.single 0 1,by
  simp [EuclideanSpace.single,PiLp.norm_single]⟩

/-- For every input tolerance, the native complete five-dimensional example has the asserted
three-coordinate splitting quality, but all maps to the centered original joint level have
distortion at least one eighth on the concentric half-radius ball. -/
theorem exists_centered_splitting_with_distortion {δ : ℝ} (hδ : 0 < δ) (e : Direction) :
    ∃ m : ℝ, ∃ hm : 0 < m,
      RiemannianMetricComplete (metric m hm) ∧ RicciBoundedBelow (metric m hm) 0 ∧
      IsComponentSplittingOnBall (metric m hm) (cartComponent m e) (boltLine e 0) (1/4) δ ∧
      cartTuple m e (boltLine e 0) = 0 ∧ sourceLevel hm e = {boltLine e 0} ∧
      ∀ ψ : riemannianBallOf (metric m hm) (boltLine e 0) (1/8) → sourceLevel hm e,
        ∃ x y : riemannianBallOf (metric m hm) (boltLine e 0) (1/8),
          (1/8 : ℝ) ≤ |(riemannianEDistOf (metric m hm) x.val y.val).toReal -
            dist (WithLp.toLp 2 (cartTuple m e x.val,ψ x))
              (WithLp.toLp 2 (cartTuple m e y.val,ψ y))| := by
  obtain ⟨m,hm,hm₁,hs⟩ := exists_componentSplitting hδ e
  have hquarter : m ≤ 1/4 := hm₁.trans (by norm_num)
  exact ⟨m,hm,metric_complete hm,ricciBoundedBelow_metric hm le_rfl,hs,
    by simp [boltLine,cartTuple_bolt hm],zero_fiber_on_riemannian_ball hm hquarter e,
    every_original_fiber_map_has_distortion hm hquarter e⟩

end DifferentialGeometry.Schwarzschild

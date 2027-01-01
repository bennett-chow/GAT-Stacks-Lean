/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216Closure
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicK
import RicciFlow.Topology.MetricSpace.LengthSpace

/-! # Box 216: the singular space `X` is a length space

The child `Box216LengthSpaceStatement` of `Box216Closure` (Bamler III, arXiv:2009.03243v2,
implicit in l.7606). A complete metric space `X` with a dense map `ι : R → X` from a Riemannian
manifold, with `d(ι a, ι b) = d_g(a, b)`, is a length space.

*Proof.* By the midpoint criterion (Burago–Burago–Ivanov, Theorem 2.4.16,
`isLengthSpace_of_forall_exists_max_dist_le`) it suffices to find approximate midpoints. For
`x, y ∈ X` and `ε > 0` choose `a, b ∈ R` with `d(x, ι a), d(y, ι b) < ε/4`. Then
`D = d_g(a, b) < d(x, y) + ε/2`, and the Riemannian distance has approximate midpoints
(`exists_riemannianEDistOf_lt_lt_of_lt_add`): some `w` has `d_g(a, w), d_g(w, b) < D/2 + ε/4`.
The triangle inequality gives `d(x, ι w), d(ι w, y) < d(x, y)/2 + ε`. Only density and the
distance identity are used; openness of `ι` is not needed.
-/

open Set Metric DifferentialGeometry
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- **`Box216LengthSpaceStatement` holds**: a complete metric space with a dense Riemannian part
whose Riemannian distance is the restriction of `d` is a length space. -/
theorem box216LengthSpaceStatement_holds : Box216LengthSpaceStatement := by
  intro n X _ _ R _ _ _ _ g ι _ hdense hd
  refine isLengthSpace_of_forall_exists_max_dist_le fun x y ε hε => ?_
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨a, ha⟩ := hdense.exists_dist_lt x hε4
  obtain ⟨b, hb⟩ := hdense.exists_dist_lt y hε4
  have hDle : dist (ι a) (ι b) < dist x y + ε / 2 := by
    have h1 := dist_triangle4 (ι a) x y (ι b)
    rw [dist_comm (ι a) x] at h1
    linarith
  have hr0 : 0 ≤ dist (ι a) (ι b) / 2 + ε / 4 := by positivity
  have hlt : riemannianEDistOf g a b < ENNReal.ofReal (dist (ι a) (ι b) / 2 + ε / 4) +
      ENNReal.ofReal (dist (ι a) (ι b) / 2 + ε / 4) := by
    rw [← hd, ← ENNReal.ofReal_add hr0 hr0, edist_lt_ofReal]
    linarith
  have hpos : 0 < ENNReal.ofReal (dist (ι a) (ι b) / 2 + ε / 4) :=
    ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨w, hw1, hw2⟩ :=
    RicciFlow.Geometry.exists_riemannianEDistOf_lt_lt_of_lt_add g hpos hpos hlt
  rw [← hd, edist_lt_ofReal] at hw1 hw2
  refine ⟨ι w, max_le ?_ ?_⟩
  · have := dist_triangle x (ι a) (ι w)
    linarith
  · have := dist_triangle (ι w) (ι b) y
    rw [dist_comm (ι b) y] at this
    linarith

end RicciFlow.Bamler.Structure

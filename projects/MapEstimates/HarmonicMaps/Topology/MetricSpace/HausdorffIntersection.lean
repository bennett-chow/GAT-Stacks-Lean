/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# Transferring inner intersections across a Hausdorff bound

An open-ball margin permits a nearby-set witness without assuming distance
attainment or closedness of either set.
-/
open Set
namespace Metric
variable {E : Type*} [PseudoMetricSpace E]

/-- A finite Hausdorff bound transfers intersection with an open ball to the
ball enlarged by that bound. No nearest point is assumed to exist. -/
theorem nonempty_inter_ball_of_hausdorffEDist_le {S T : Set E} {x : E} {r ε : ℝ}
    (hε : 0 ≤ ε) (hS : (S ∩ ball x r).Nonempty)
    (hH : hausdorffEDist S T ≤ ENNReal.ofReal ε) :
    (T ∩ ball x (r + ε)).Nonempty := by
  obtain ⟨a, haS, har⟩ := hS
  have ha : dist a x < r := har
  have hp : 0 < r + ε - dist a x := by linarith
  have he : ENNReal.ofReal ε < ENNReal.ofReal (r + ε - dist a x) :=
    (ENNReal.ofReal_lt_ofReal_iff hp).mpr (by linarith)
  obtain ⟨b, hb, hab⟩ := exists_edist_lt_of_hausdorffEDist_lt haS (hH.trans_lt he)
  have hd : dist a b < r + ε - dist a x := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hp] at hab
    exact hab
  refine ⟨b, hb, ?_⟩
  have ht := dist_triangle b a x
  rw [dist_comm b a] at ht
  change dist b x < r + ε
  linarith

end Metric

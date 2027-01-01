/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Topology.MetricSpace.LengthSpace
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactPathAvoidance

/-!
# The pinned DifferentialGeometry length-space predicate

The pinned DifferentialGeometry dependency defines `IsApproxLengthSpace` for pseudometric
spaces (in its Perelman canonical-neighborhood file): any two points are joined by a path whose
variation over `[0, 1]` is less than their distance plus any `η > 0`. Its path length is the same
variation of `Path.extend` over `Set.Icc 0 1` as `Path.eLength`. This bridge identifies it with
`IsLengthSpace`, so the general module, which does not import that heavy closure, is not a silent
duplicate.
-/

open scoped ENNReal

/-- For pseudometric spaces, `IsLengthSpace` is the pinned DifferentialGeometry predicate
`IsApproxLengthSpace`. -/
theorem isLengthSpace_iff_isApproxLengthSpace {Y : Type*} [PseudoMetricSpace Y] :
    IsLengthSpace Y ↔
      DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.IsApproxLengthSpace Y := by
  refine ⟨fun h v w η hη => ?_, fun h => isLengthSpace_iff.2 fun v w r hr => ?_⟩
  · refine h.exists_eLength_lt ?_
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hη)
  · rw [edist_dist] at hr
    by_cases htop : r = ∞
    · obtain ⟨γ, hγ⟩ := h v w 1 one_pos
      exact ⟨γ, htop ▸ hγ.trans ENNReal.ofReal_lt_top⟩
    · have hd : dist v w < r.toReal := by
        rwa [← ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg htop]
      obtain ⟨γ, hγ⟩ := h v w (r.toReal - dist v w) (sub_pos.2 hd)
      refine ⟨γ, ?_⟩
      rwa [add_sub_cancel, ENNReal.ofReal_toReal htop] at hγ

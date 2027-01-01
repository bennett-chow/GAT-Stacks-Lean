/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.LengthSpace
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.GeometricModel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrbifoldCutoff
import RicciFlow.Topology.MetricSpace.LengthSpaceSegments
import RicciFlow.Topology.MetricSpace.ProperLengthSpace

/-! # Properness and minimizing segments for the actual orbifold metric -/
noncomputable section
open Set Filter Metric Function
open scoped Topology
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- A complete isolated orbifold equipped with its chain distance is proper. -/
theorem properSpace_of_complete_chain_metric [CompleteSpace X]
    (hd : ∀ x y, edist x y = g.lengthEDist x y) : ProperSpace X := by
  let : WeaklyLocallyCompactSpace X := ⟨fun p => by
    obtain ⟨φ, _, hone, hK, _⟩ := A.exists_smooth_bump isOpen_univ (mem_univ p)
    refine ⟨tsupport φ, hK, ?_⟩
    filter_upwards [hone] with y hy
    exact subset_closure (Function.mem_support.mpr (hy.trans_ne one_ne_zero))⟩
  exact Metric.properSpace_of_complete_locallyCompact_length (g.isLengthSpace_of_chain_metric hd)

/-- Geodesic existence for the original singularity model includes pairs
with a singular endpoint. The segment has the original physical arclength. -/
theorem CylindricalModel.exists_arclength_segment (h : CylindricalModel g f) (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s-t| := by
  let : CompleteSpace X := h.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric h.length
  exact exists_arclength_segment_of_isLengthSpace (g.isLengthSpace_of_chain_metric h.length) x y

end BryantOrbifold

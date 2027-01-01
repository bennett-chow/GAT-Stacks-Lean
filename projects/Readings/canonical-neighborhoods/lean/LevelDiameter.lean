import Mathlib.Topology.MetricSpace.Lipschitz

namespace RicciFlow.LevelDiameter

/-- Lift two inner points and compare both distances in the ambient metric. -/
theorem outer_preimages {M : Type*} [MetricSpace M] {inner outer : Set M}
    {P : M → M} (honto : Set.SurjOn P outer inner)
    (hP : LipschitzOnWith 1 P outer) (hbounded : Bornology.IsBounded outer)
    {u v : M} (hu : u ∈ inner) (hv : v ∈ inner) :
    ∃ u' ∈ outer, ∃ v' ∈ outer, P u' = u ∧ P v' = v ∧
      dist u v ≤ dist u' v' ∧ dist u' v' ≤ Metric.diam outer := by
  obtain ⟨u', hu', rfl⟩ := honto hu
  obtain ⟨v', hv', rfl⟩ := honto hv
  refine ⟨u', hu', v', hv', rfl, rfl, ?_, Metric.dist_le_diam_of_mem hbounded hu' hv'⟩
  simpa using hP.dist_le_mul u' hu' v' hv'

end RicciFlow.LevelDiameter

#print axioms RicciFlow.LevelDiameter.outer_preimages

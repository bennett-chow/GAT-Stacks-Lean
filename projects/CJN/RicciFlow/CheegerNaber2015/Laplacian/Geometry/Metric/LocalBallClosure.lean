/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.Geodesic

/-! Local compactness of a larger metric ball gives actual closure of the smaller ball. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

/-- Compactness of one larger closed ball suffices for the smaller closed ball
to lie in the closure of the corresponding open ball. -/
theorem riemannianClosedBallOf_subset_closure_of_compact
    (g : SmoothRiemannianMetric I M) (o : M) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hK : IsCompact (riemannianClosedBallOf g o R)) :
    riemannianClosedBallOf g o r ⊆ closure (riemannianBallOf g o r) := by
  intro x hx
  by_cases hxr : x ∈ riemannianBallOf g o r
  · exact subset_closure hxr
  have he : riemannianEDistOf g o x = ENNReal.ofReal r := le_antisymm hx (le_of_not_gt hxr)
  have hR : riemannianEDistOf g o x < ENNReal.ofReal R := by
    rw [he]
    exact (ENNReal.ofReal_lt_ofReal_iff (hr.trans hrR)).mpr hrR
  obtain ⟨γ, hzero, hend, hγ, hd⟩ :=
    exists_distance_parametrized_minimizer_of_isCompact_riemannianClosedBall g o x hR hK
  have hdist : (riemannianEDistOf g o x).toReal = r := by
    rw [he, ENNReal.toReal_ofReal hr.le]
  rw [hdist] at hend hγ hd
  have hcont : ContinuousWithinAt γ (Ico 0 r) r :=
    (hγ.continuousOn r ⟨hr.le, le_rfl⟩).mono Ico_subset_Icc_self
  rw [← hend]
  apply hcont.mem_closure (by rw [closure_Ico hr.ne]; exact ⟨hr.le, le_rfl⟩)
  intro t ht
  change riemannianEDistOf g o (γ t) < ENNReal.ofReal r
  rw [← hzero, hd 0 ⟨le_rfl, hr.le⟩ t ⟨ht.1, ht.2.le⟩]
  simpa only [zero_sub, abs_neg, abs_of_nonneg ht.1] using
    (ENNReal.ofReal_lt_ofReal_iff hr).mpr ht.2

end DifferentialGeometry

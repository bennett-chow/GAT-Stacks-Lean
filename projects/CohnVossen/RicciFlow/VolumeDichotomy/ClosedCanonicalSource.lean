/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDiagonalSuper

/-! # Source rescalings for the canonical minus-one recentering

The literal source scale is Q/2 and the old source time is t_j+(2s-1)/Q.
Together with CanonicalRecenter this is the normalization needed to compare to
the desired canonical shrinker through every new time h<1/2. Identifying the
comparison maps and their smooth convergence is a separate geometric step.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {B : ClosedBlowupSource (E := E) (N := N)} {n : ℕ}
namespace ClosedPoleSlabTail

/-- The exact source metric underlying the canonical recentering; the fixed
spatial diffeomorphism is applied to the comparison maps on the limit side. -/
def recanonicalMetric (W : ClosedPoleSlabTail B (2 * n + 1) 1 zero_le_one)
    (i : ℕ) (s : ℝ) : SmoothRiemannianMetric 𝓘(ℝ, E) N :=
  scaleMetric (B.scale (W.offset + i) / 2) (div_pos (B.scale_pos _) (by norm_num))
    (B.flow.family.metric (closedPoleSourceTime B 1 (W.offset + i) +
      s / (B.scale (W.offset + i) / 2)))

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The new source time is literally old canonical time minus one plus twice
new time; this records the pole location needed for density comparisons. -/
theorem recanonical_source_time_eq
    (W : ClosedPoleSlabTail B (2 * n + 1) 1 zero_le_one) (i : ℕ) (s : ℝ) :
    closedPoleSourceTime B 1 (W.offset + i) + s / (B.scale (W.offset + i) / 2) =
      B.time (W.offset + i) + (2 * s - 1) / B.scale (W.offset + i) := by
  unfold closedPoleSourceTime
  field_simp
  ring

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Every new closed slab through h≤1/2 lies in the actual regular source
interval; in particular this is not an assumed future extension of the source. -/
theorem recanonical_source_time_interior
    (W : ClosedPoleSlabTail B (2 * n + 1) 1 zero_le_one) (i : ℕ)
    {h : ℝ} (hh : h ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (-((n : ℝ) + 1)) h) :
    closedPoleSourceTime B 1 (W.offset + i) + s / (B.scale (W.offset + i) / 2) ∈
      Ioo 0 B.T := by
  have ht : (2 * s) ∈ (closedPoleSlab (2 * n + 1) 1 zero_le_one).carrier := by
    constructor
    · push_cast
      linarith [hs.1]
    · linarith [hs.2]
  have he : s / (B.scale (W.offset + i) / 2) = (2 * s) / B.scale (W.offset + i) := by
    field_simp
  rw [he]
  exact W.interior i (2 * s) ht

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The exact canonically recentered closed-source metrics satisfy the native
Ricci-flow predicate, with local smoothness at all boundary times. -/
theorem recanonicalNativeRicciFlowOn
    (W : ClosedPoleSlabTail B (2 * n + 1) 1 zero_le_one) (i : ℕ)
    {h : ℝ} (hh : h ≤ 1 / 2) :
    RicciFlow.Geometry.IsRicciFlowOn (W.recanonicalMetric i) (Icc (-((n : ℝ) + 1)) h) := by
  let : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  exact nativeRicciFlowOn_of_solutionOn_regular_subset
    (parabolicSolution B.flow (closedPoleSourceTime B 1 (W.offset + i))
      (B.scale (W.offset + i) / 2) (div_pos (B.scale_pos _) (by norm_num)) (W.time_mem i))
    (parabolicSolution_isSolutionOn B.flow B.isSolution
      (closedPoleSourceTime B 1 (W.offset + i))
      (B.scale (W.offset + i) / 2) (div_pos (B.scale_pos _) (by norm_num)) (W.time_mem i))
    (fun _ hs => W.recanonical_source_time_interior i hh hs)

end ClosedPoleSlabTail
end RicciFlow.VolumeDichotomy

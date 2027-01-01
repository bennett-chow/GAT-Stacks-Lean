/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalSource

/-! # The two parabolic rescalings of the closed diagonal in Appendix B

The inner scale comes from the closed singularity model. The outer scale is
the scalar curvature at the chosen escaping shrinker point. Each inner
sequence retains its own fixed outer scale before taking the diagonal.
-/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Number of old canonical time units needed by the n-th scalar-scale slab. -/
def scalarSourceDepth (n : ℕ) (q : ℝ) : ℕ := ⌈((n : ℝ) + 1) / q⌉₊

theorem scalarSourceDepth_covers {n : ℕ} {q s h : ℝ} (hq : 0 < q) (hh : h ≤ q / 2)
    (hs : s ∈ Icc (-((n : ℝ) + 1)) h) :
    s / q ∈ Icc (-((scalarSourceDepth n q : ℝ) + 1)) (1 / 2) := by
  have hdepth : ((n : ℝ) + 1) / q ≤ (scalarSourceDepth n q : ℝ) := Nat.le_ceil _
  have hlow := div_le_div_of_nonneg_right hs.1 hq.le
  rw [neg_div] at hlow
  exact ⟨by linarith, (div_le_iff₀ hq).mpr (by linarith [hs.2])⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)] {B : ClosedBlowupSource (E := E) (N := N)}

namespace ClosedPoleSlabTail
variable {k : ℕ} (W : ClosedPoleSlabTail B (2 * k + 1) 1 zero_le_one)

/-- Product of the outer scalar scale and the inner recanonicalized scale. -/
def scalarSourceScale (j : ℕ) (q : ℝ) := q * (B.scale (W.offset + j) / 2)

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
theorem scalarSourceScale_pos (j : ℕ) {q : ℝ} (hq : 0 < q) : 0 < W.scalarSourceScale j q :=
  mul_pos hq (half_pos (B.scale_pos _))

/-- Actual closed source family on the outer scalar time coordinate. -/
def scalarRecanonicalMetric (j : ℕ) {q : ℝ} (hq : 0 < q) (s : ℝ) :
    SmoothRiemannianMetric 𝓘(ℝ, E) N :=
  scaleMetric (W.scalarSourceScale j q) (W.scalarSourceScale_pos j hq)
    (B.flow.family.metric (closedPoleSourceTime B 1 (W.offset + j) + s / W.scalarSourceScale j q))

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
theorem scalar_source_time_eq (j : ℕ) {q : ℝ} (hq : 0 < q) (s : ℝ) :
    closedPoleSourceTime B 1 (W.offset + j) + s / W.scalarSourceScale j q =
      B.time (W.offset + j) + (2 * s / q - 1) / B.scale (W.offset + j) := by
  dsimp only [closedPoleSourceTime, scalarSourceScale]
  field_simp [hq.ne', (B.scale_pos _).ne']
  ring

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- This identity identifies the geometric comparison target for the inner
limit at fixed q, including every metric coefficient at the chosen time. -/
theorem scalarRecanonicalMetric_eq (j : ℕ) {q : ℝ} (hq : 0 < q) (s : ℝ) :
    W.scalarRecanonicalMetric j hq s = scaleMetric q hq (W.recanonicalMetric j (s / q)) := by
  have he : s / W.scalarSourceScale j q = (s / q) / (B.scale (W.offset + j) / 2) := by
    simp only [scalarSourceScale, div_div]
  unfold scalarRecanonicalMetric recanonicalMetric
  rw [he]
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  simp only [scaleMetric_inner, scalarSourceScale]
  ring

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
theorem scalar_source_time_interior {n j : ℕ} {q h : ℝ} (hq : 0 < q) (hh : h ≤ q / 2)
    (hd : scalarSourceDepth n q ≤ k) {s : ℝ} (hs : s ∈ Icc (-((n : ℝ) + 1)) h) :
    closedPoleSourceTime B 1 (W.offset + j) + s / W.scalarSourceScale j q ∈ Ioo 0 B.T := by
  have hs' := scalarSourceDepth_covers hq hh hs
  have hk : (scalarSourceDepth n q : ℝ) ≤ k := by exact_mod_cast hd
  rw [show s / W.scalarSourceScale j q = (s / q) / (B.scale (W.offset + j) / 2) by
    simp only [scalarSourceScale, div_div]]
  exact W.recanonical_source_time_interior j (h := 1 / 2) le_rfl ⟨by linarith [hs'.1], hs'.2⟩

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The doubly rescaled family is an actual Ricci flow across the whole
requested slab, including both endpoints, for every positive q. -/
theorem scalarRecanonicalRicciFlowOn {n : ℕ} (j : ℕ) {q h : ℝ} (hq : 0 < q)
    (hh : h ≤ q / 2) (hd : scalarSourceDepth n q ≤ k) :
    RicciFlow.Geometry.IsRicciFlowOn (W.scalarRecanonicalMetric j hq)
      (Icc (-((n : ℝ) + 1)) h) := by
  let : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  exact nativeRicciFlowOn_of_solutionOn_regular_subset
    (parabolicSolution B.flow (closedPoleSourceTime B 1 (W.offset + j))
      (W.scalarSourceScale j q) (W.scalarSourceScale_pos j hq) (W.time_mem j))
    (parabolicSolution_isSolutionOn B.flow B.isSolution (closedPoleSourceTime B 1 (W.offset + j))
      (W.scalarSourceScale j q) (W.scalarSourceScale_pos j hq) (W.time_mem j))
    (fun _ hs => W.scalar_source_time_interior hq hh hd hs)
end ClosedPoleSlabTail
end RicciFlow.VolumeDichotomy

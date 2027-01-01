/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.TrajectoryIntegrability
import RicciFlow.Analysis.Integration.AveragedDistance

/-!
# Averaged distance recovery from actual geometric trajectories

Length, action, their integrability, and the pointwise geometric inequalities
are produced from the actual compact-support flow. A map into a pseudometric
target must be nonexpanding for the intrinsic Riemannian extended distance;
the completion embedding is the intended later consumer. This hypothesis
does not compare terminal and incoming metrics.
The initial measure is arbitrary finite positive mass. Endpoint cost
integrability is explicit and will be supplied by the source cost estimates.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable [MeasurableSpace M] [OpensMeasurableSpace M]
/-- Average actual compact-support trajectories, retaining the true initial measure mass. -/
theorem dist_le_endpoint_cost_add_sqrt_compactSupport_action
    (h : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    {Z : Type*} [PseudoMetricSpace Z] (ι : M → Z)
    (hι : ∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf h x y)
    (μ : Measure M) [IsFiniteMeasure μ] (hmass : 0 < μ.real Set.univ)
    {L : ℝ} (hL : 0 ≤ L) (p q : Z)
    (hp : Integrable (fun x => dist p (ι x)) μ)
    (hq : Integrable (fun x => dist
      (ι (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x L)) q) μ) :
    let γ := _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp
    dist p q ≤
      ((∫ x, dist p (ι x) ∂μ) + (∫ x, dist (ι (γ x L)) q ∂μ)) / μ.real Set.univ +
      Real.sqrt (L * (∫ x, (∫ s in (0 : ℝ)..L,
        h.inner (γ x s) (v (γ x s)) (v (γ x s))) ∂μ) / μ.real Set.univ) := by
  dsimp only
  apply _root_.Metric.dist_le_endpoint_cost_add_sqrt_action hmass hp hq
    (memLp_two_compactSupportTrajectory_length h v hsupp μ hL)
    (integrable_compactSupportTrajectory_action h v hsupp μ hL)
  · apply Filter.Eventually.of_forall
    intro x
    have he := hι x (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x L)
    rw [edist_dist] at he
    have hr := (ENNReal.ofReal_le_iff_le_toReal
      (compactSupportTrajectories_edist_ne_top h v hsupp hL x)).mp he
    exact hr.trans (compactSupportTrajectories_distance_le_length h v hsupp hL x)
  · exact Filter.Eventually.of_forall
      (fun x => compactSupportTrajectories_length_sq_le_action h v hsupp hL x)
end DifferentialGeometry.Geometry.Riemannian


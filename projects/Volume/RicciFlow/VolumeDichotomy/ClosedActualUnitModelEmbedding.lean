/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricModelKernelData

/-! # The actual unit-slice reference embedding of the fixed metric model -/
noncomputable section
open Set Filter Function Topology DifferentialGeometry Bamler Bamler.MetricFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- At physical time minus one the actual action pulls a fixed unit metric model
back to an open local metric model of the original unit slice. -/
theorem actual_unit_model_reference_embedding {I : Set ℝ} {F : MetricFlow.{u} I}
    {μ : F.ConjugateHeatFlow} {hI : IsSolitonTimes I} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : SolitonModel hI F μ X)
    (b : I) (hb : (b : ℝ) = -1)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X)
    (hj : Topology.IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y) :
    IsOpenEmbedding (A.phiInv b ∘ j) ∧ ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (A.phiInv b (j x)) (A.phiInv b (j y)) = riemannianEDistOf M.metric x y := by
  let : NeZero (solitonScale b) := ⟨(solitonScale_pos (hI.neg b.2)).ne'⟩
  have he : IsOpenEmbedding (A.phiInv b) := (A.slice b).symm.toHomeomorph.isOpenEmbedding.comp
    (ScaledMetric.homeomorph (solitonScale b) X).isOpenEmbedding
  refine ⟨he.comp hj,?_⟩
  intro p
  obtain ⟨B,hB,localDistance⟩ := distances p
  refine ⟨B,hB,?_⟩
  intro x hx y hy
  rw [edist_dist,A.dist_eq,A.phi_phiInv,A.phi_phiInv]
  simpa [solitonScale,hb,edist_dist] using localDistance x hx y hy

end RicciFlow.VolumeDichotomy

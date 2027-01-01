/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.Cover

/-! In a neighborhood of each positive polar argument, Euclidean lifts measure cone chords. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace Metric.SplitCone.SmoothAngularLink
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.FourManifold
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable {n k : ℕ} {Z : Type*} [MetricSpace Z] [CompactSpace Z]

/-- A round covering lift of the unit link extends radially as a genuine local
isometry for the original transverse cone distances at all positive radii. -/
theorem exists_local_quotient_lift_distance (S : SmoothAngularLink n k 3 Z) (hn : n = k + 3 + 1)
    (Q : RoundSphereQuotient V₄ 3) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q), Diffeomorph.pullbackMetricCross Q.gQuot e = S.linkMetric →
    ∀ p : positiveRadius × S³, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      dist (transverseParameterRay (rayCover Q e a)) (transverseParameterRay (rayCover Q e b)) =
        dist (a.1.val • a.2.val) (b.1.val • b.2.val) := by
  let := S.linkAtlas
  let := S.linkManifold
  intro e he p
  let F := rayCover Q e
  have hf := isLocalDiffeomorph_rayCover Q e
  obtain ⟨A,hA,h₁⟩ := S.exists_local_transverse_distance hn (F p)
  obtain ⟨B,hB,h₂⟩ := exists_local_distance_of_isometric_differential
    (smoothConeMetric (roundMetric (E := V₄) (n := 3))) (smoothConeMetric S.linkMetric)
    F hf (inner_rayCover Q e S.linkMetric he) p
  obtain ⟨C,hC,h₃⟩ := exists_local_roundPolarFour_distance p
  refine ⟨F ⁻¹' A ∩ B ∩ C, inter_mem (inter_mem
    (hf.contMDiff.continuous.continuousAt.preimage_mem_nhds hA) hB) hC, ?_⟩
  intro a ha b hb
  have hh := (h₁ _ ha.1.1 _ hb.1.1).symm.trans ((h₂ _ ha.1.2 _ hb.1.2).symm.trans
    (h₃ _ ha.2 _ hb.2))
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using congrArg ENNReal.toReal hh

end Metric.SplitCone.SmoothAngularLink

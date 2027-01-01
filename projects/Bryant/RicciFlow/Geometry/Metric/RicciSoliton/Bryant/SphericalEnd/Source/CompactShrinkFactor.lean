/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SplitShrinkerClassification
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ModelCoverCylinderQuotient
import DifferentialGeometry.Topology.Covering.SimplyConnectedCover

/-! # Roundness of a compact three-dimensional transverse shrinker

We use the model-cover classification in Ziyang Qin's library. Compactness excludes
the Gaussian and cylindrical covers. A simply connected transverse level then has
the whole round sphere as its normalized metric.
-/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => DifferentialGeometry.Topology.Morse.MorseModel 3
local notation "J₃" => 𝓘(ℝ,D₃)
private local instance : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨by simp⟩
variable {N : Type*} [TopologicalSpace N] [ChartedSpace D₃ N] [IsManifold J₃ ∞ N]
  [T2Space N] [SigmaCompactSpace N] [CompactSpace N] {h : SmoothRiemannianMetric J₃ N}
  {b : C^∞⟮J₃, N; ℝ⟯}

/-- The normalized compact factor admits a smooth Riemannian cover by the round three-sphere. -/
theorem HasClassifiedThreeCover.exists_round_cover (hc : HasClassifiedThreeCover h b) :
    ∃ cover : Metric.sphere (0 : E₄) 1 → N, solitonModelCovering roundThreeSphereShrinkerMetric
      roundThreeSphereShrinkerPotential h b cover := by
  rcases hc with ⟨_,he⟩ | hround | ⟨_,hcy⟩
  · let D := gaussianSolitonModelCoveringDiffeomorph he
    have hn := not_compactSpace_iff.mpr (inferInstance : NoncompactSpace E₃)
    exact (hn D.symm.toHomeomorph.compactSpace).elim
  · exact hround
  · let := noncompactSpace_of_solitonModelCovering_roundThreeCylinder hcy
    exact ((not_compactSpace_iff.mpr (inferInstance : NoncompactSpace N)) inferInstance).elim

/-- On a compact simply connected transverse level the normalized metric is round,
and the normalized soliton potential is identically three halves. -/
theorem isometric_round_factor_of_compact_simplyConnected [SimplyConnectedSpace N]
    (hc : HasClassifiedThreeCover h b) :
    ∃ D : Metric.sphere (0 : E₄) 1 ≃ₘ⟮𝓡 3,J₃⟯ N,
      Diffeomorph.pullbackMetricCross h D = roundThreeSphereShrinkerMetric ∧
        ∀ y, b y = 3 / 2 := by
  obtain ⟨cover,hcover⟩ := hc.exists_round_cover
  let : ConnectedSpace (Metric.sphere (0 : E₄) 1) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp : 1 < Module.finrank ℝ E₄)) 0 zero_le_one)
  let : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace D₃ N
  let D := (solitonModelCovering_isLocalDiffeomorph hcover).diffeomorphOfBijective
    (solitonModelCovering_isCoveringMap hcover).bijective_of_simplyConnected
  refine ⟨D,?_,?_⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [Diffeomorph.pullbackMetricCross_inner]
    exact (solitonModelCovering_metric hcover y v w).symm
  · intro y
    obtain ⟨z,rfl⟩ := solitonModelCovering_surjective hcover y
    exact (solitonModelCovering_potential hcover z).symm.trans
      (roundThreeSphereShrinkerPotential_apply z)

end BryantBlueprint.SphericalEnd

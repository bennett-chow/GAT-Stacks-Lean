/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.BoundaryRecovery

/-! # How a Sobolev lower bound identifies the Lipschitz disk infimum

The geometric recovery sequence is due to the DifferentialGeometry contributors.
The source guide specifies the pinned implementation and its hypotheses. -/

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.Geometry.PlateauRecovery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [PreconnectedSpace M]

-- BEGIN READER energy_eq_lipschitz_infimum
theorem energy_eq_lipschitz_infimum
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ => γ (t : loopCircle)))
    (q : C(closedDisk, M))
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension q) (Metric.ball (0 : ℂ) 1))
    (hE : IntegrableOn (diskMapEnergyDensity g (diskExtension q)) (Metric.closedBall (0 : ℂ) 1))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ)
    (hlower : ∀ u ∈ weaklyMonotoneDiskCompetitors g γ,
      riemannianDiskEnergy g q ≤ riemannianDiskEnergy g u) :
    riemannianDiskEnergy g q = sInf
      ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) ''
        weaklyMonotoneDiskCompetitors g γ) := by
  obtain ⟨qn, _, _, hqn, _, _, _, _, _, _, _, hinf⟩ :=
    exists_weakly_monotone_disks_tendsto_energy_of_contMDiffOn
      g γ hγ q hq hE τ hτ hτ0 hτ1 hτ2 htrace
  refine le_antisymm (le_csInf ⟨_, qn 0, hqn 0, rfl⟩ ?_) hinf
  rintro _ ⟨u, hu, rfl⟩
  exact hlower u hu
-- END READER energy_eq_lipschitz_infimum
end RicciFlow.Geometry.PlateauRecovery

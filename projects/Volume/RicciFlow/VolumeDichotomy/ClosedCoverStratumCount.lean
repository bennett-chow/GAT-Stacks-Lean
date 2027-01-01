/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoverPointwiseRegularity
import RicciFlow.Bamler.Structure.StrongStratificationCover

/-! # Counting physical closed-flow balls over a prescribed pole window -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- Bad points in the physical terminal neighborhood are covered at a
prescribed physical target scale. Every center is also a point of that
neighborhood. The estimate is independent of its flow and point. -/
theorem exists_physical_radius_sublevel_window_cover
    (hdim : Module.finrank ℝ E = 4) {η Y : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (H : ClosedPastUnitTwoBranchRadius E N (max 0 (parabolicBallNashLowerBudget 4 Y)) η)
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) (hS : IsSolutionOn S)
    (hD : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    {K : KernelFunction N} {a b : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (o : N × ℝ) (A T R σ r : ℝ≥0) (hR : 0 < (R : ℝ)) (hA : A ≤ R) (hT : T ≤ R ^ 2)
    (hσ : (σ : ℝ) ∈ Ioo (0 : ℝ) η) (hσr : σ * R ≤ r) (hrR : r ≤ R)
    (hbuf : a ≤ o.2 - 2 * (R : ℝ) ^ 2)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - (R : ℝ) ^ 2) o.2 o.1) :
    ∃ C : Finset (N × ℝ), (C.card : ℝ) ≤ strongStratificationCoverConstant 4 Y η *
        (σ : ℝ) ^ (-2 - η) ∧ ∀ z ∈ kernelParabolicNeighborhood hK o A T 0,
        curvatureRadius S z.1 z.2 ≤ ENNReal.ofReal ((η / 2) * ((σ : ℝ) * R)) →
        ∃ c ∈ C, z ∈ kernelParabolicBall hK c r := by
  let B := {z : N × ℝ | z ∈ kernelParabolicNeighborhood hK o A T 0 ∧
    curvatureRadius S z.1 z.2 ≤ ENNReal.ofReal ((η / 2) * ((σ : ℝ) * R))}
  have hSR : ∀ t ∈ Ioo a b, ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (S.base.metric t) x v v ≤
        deriv (fun s => (S.base.metric s).inner x v v) t := by
    intro t ht x v
    have hd := metricDerivAt S hS ⟨t, hflow ht⟩ x v v
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) x (vec2 v v)) t at hd
    simpa only [SolutionOn.family_metric, DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
      using hd.deriv.ge
  have hball : kernelParabolicNeighborhood hK o A T 0 ⊆ kernelParabolicBall hK o R := by
    apply kernelParabolicNeighborhood_mono hK hg hSR o hA hT bot_le
    change a ≤ o.2 - (R : ℝ) ^ 2
    linarith [sq_nonneg (R : ℝ)]
  obtain ⟨C, hCB, hcard, hcov⟩ := exists_finset_scaleNormalized_strong_stratum_cover
    2 o R σ hR ⟨hη.1, by linarith [hη.2]⟩ hσ hS hK hg hflow hcarrier B (by
      intro z hz
      exact ⟨closed_radius_sublevel_mem_strong_stratum hdim hη H S hS hD hreg hK hg
        hflow hcarrier o z R hR hbuf hN (hball hz.1) (mul_nonneg σ.coe_nonneg R.coe_nonneg)
        hz.2, hball hz.1⟩) hN hbuf
  refine ⟨C, by simpa only [hdim, Nat.cast_ofNat] using hcard, ?_⟩
  intro z hz hbad
  obtain ⟨c, hc, hsmall⟩ := mem_iUnion₂.mp (hcov (show z ∈ B from ⟨hz, hbad⟩))
  refine ⟨c, hc, kernelParabolicBall_mono hK hg hSR c hσr ?_ hsmall⟩
  have htime := (kernelParabolicNeighborhood_time_bounds hK (hball (hCB hc).1)).2.2.1
  change o.2 - (R : ℝ) ^ 2 ≤ c.2 at htime
  change a ≤ c.2 - (r : ℝ) ^ 2
  have hs : (r : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ r.coe_nonneg hrR 2
  linarith

end RicciFlow.VolumeDichotomy

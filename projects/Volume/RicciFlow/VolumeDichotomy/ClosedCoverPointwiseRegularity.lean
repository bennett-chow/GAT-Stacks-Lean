/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentPhysical
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentExclusion
import RicciFlow.Bamler.Entropy.ParabolicBallLower

/-! # Radius sublevels in the strong stratum on arbitrary closed terminal slabs -/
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

/-- At a point of the original pole ball, a small true curvature radius
rules out both separating alternatives on every intermediate scale. The
pointed entropy and the entire splitting windows follow from one central
Nash bound and a two-radius buffer. -/
theorem closed_radius_sublevel_mem_strong_stratum
    (hdim : Module.finrank ℝ E = 4) {η Y : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (H : ClosedPastUnitTwoBranchRadius E N (max 0 (parabolicBallNashLowerBudget 4 Y)) η)
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) (hS : IsSolutionOn S)
    (hD : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    {K : KernelFunction N} {a b : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (o z : N × ℝ) (R : ℝ≥0) (hR : 0 < (R : ℝ)) (hbuf : a ≤ o.2 - 2 * (R : ℝ) ^ 2)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - (R : ℝ) ^ 2) o.2 o.1)
    (hz : z ∈ kernelParabolicBall hK o R) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hr : curvatureRadius S z.1 z.2 ≤ ENNReal.ofReal ((η / 2) * ℓ)) :
    z ∈ scaleNormalizedStrongQuantitativeStratum S K η 2 ℓ (ENNReal.ofReal (η*R)) := by
  have hzt := (kernelParabolicNeighborhood_time_bounds hK hz).2.2.1
  change o.2-(R : ℝ)^2 ≤ z.2 at hzt
  have hzb : z.2 ≤ b := (kernelParabolicNeighborhood_time_bounds hK hz).2.2.2.1
  have hza : a ≤ z.2 := by linarith [sq_nonneg (R : ℝ)]
  have hT := hcarrier ⟨hza, hzb⟩
  apply closedPast_mem_strong_stratum_of_curvatureRadius_le S K 2 z.1 hT
    (half_pos hη.1) hℓ hr
  intro u hul huupper halt
  have hu : 0 < u := hℓ.trans_lt hul
  have huη : u < η*(R : ℝ) := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hη.1 hR)).mp huupper
  have huR : u ≤ (R : ℝ)/2 := by linarith [mul_lt_mul_of_pos_right hη.2 hR]
  have hent := pointedNashEntropy_ge_of_mem_kernelParabolicBall S hS hK hg hflow hcarrier
    o z R hR hbuf hz ⟨hu, huR⟩ hN
  rw [hdim] at hent
  have hi := pow_le_pow_left₀ hu.le huη.le 2
  have hscaled : η⁻¹*u^2 ≤ η*(R : ℝ)^2 := by
    calc
      _ ≤ η⁻¹*(η*(R : ℝ))^2 := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hη.1.le)
      _ = _ := by field_simp [hη.1.ne']
  have ha : a ≤ splittingStart z.2 η u := by
    dsimp only [splittingStart]
    linarith [mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith [hη.2]) (sq_nonneg (R : ℝ))]
  have hs := hK.mono (hg.metricFamilySmoothOn (hza.trans hzb)) le_rfl hzb
  apply closedPast_physical_twoBranch_radius H ⟨hη.1, by linarith [hη.2]⟩ S hS hD hreg hs
    (hg.mono le_rfl hzb) (fun t ht => hcarrier ⟨ha.trans ht.1, ht.2.trans hzb⟩) ha hT hu z.1
  · exact (neg_le_neg (le_max_right 0 _)).trans hent
  · rcases halt with ⟨_, h3⟩ | ⟨_, hstat, h1⟩
    · exact Or.inl (by simpa using h3)
    · exact Or.inr ⟨by simpa using h1, hstat⟩

end RicciFlow.VolumeDichotomy

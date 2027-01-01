/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentRegion
import RicciFlow.Bamler.Structure.StrongSplitting
import RicciFlow.Bamler.Entropy.ParabolicBallLower

/-! # Exact entropy and time margins at covered points -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}

/-- The original two-radius band supplies both the full splitting-time window
and a uniform target entropy. Neither is an extra geometric regularity premise. -/
theorem closedPast_target_entropy_and_window
    (hdim : Module.finrank ℝ E = 4) {η Y : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} (R : ℝ≥0) (hR : 0 < (R : ℝ)) (p : M)
    (hK : IsEvolvingHeatKernel S.base.metric (-2 * (R : ℝ) ^ 2) 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (-2 * (R : ℝ) ^ 2) 0)
    (hflow : Ioo (-2 * (R : ℝ) ^ 2) 0 ⊆ D.regular)
    (hcarrier : Icc (-2 * (R : ℝ) ^ 2) 0 ⊆ D.carrier)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (-(R : ℝ) ^ 2) 0 p)
    (z : M × ℝ) (hz : z ∈ kernelParabolicBall hK (p, 0) R)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (η * (R : ℝ))) :
    Icc (splittingStart z.2 η u) z.2 ⊆ D.carrier ∧
      -parabolicBallNashLowerBudget 4 Y ≤
        pointedNashEntropy S.base.metric K (z.2 - u ^ 2) z.2 z.1 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hhalf : u ≤ (R : ℝ) / 2 := by
    nlinarith [hu.2, mul_lt_mul_of_pos_right hη.2 hR]
  have htarget := pointedNashEntropy_ge_of_mem_kernelParabolicBall S hS hK hg hflow
    hcarrier (p, 0) z R hR (by simp) hz ⟨hu.1, hhalf⟩ (by simpa using hN)
  rw [hdim] at htarget
  refine ⟨?_, htarget⟩
  obtain ⟨hbase, hpole, hy, hyb, hplus, hcost⟩ := hz
  intro t ht
  apply hcarrier
  constructor
  · have hzt : -(R : ℝ) ^ 2 ≤ z.2 := by
      simpa only [zero_sub, NNReal.coe_pow] using hy
    have hu2 : u ^ 2 ≤ η ^ 2 * (R : ℝ) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hu.1.le hu.2.le 2
    have hprod : η⁻¹ * u ^ 2 ≤ η * (R : ℝ) ^ 2 := by
      calc
        _ ≤ η⁻¹ * (η ^ 2 * (R : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hu2 (inv_nonneg.mpr hη.1.le)
        _ = _ := by field_simp [hη.1.ne']
    dsimp only [splittingStart] at ht
    have hηR : η * (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (by linarith [hη.2])
    linarith only [ht.1, hprod, hzt, hηR]
  · exact ht.2.trans hyb

end RicciFlow.VolumeDichotomy

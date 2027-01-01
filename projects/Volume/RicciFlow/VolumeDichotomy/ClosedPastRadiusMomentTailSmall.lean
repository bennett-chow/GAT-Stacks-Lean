/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentCover
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentBallVolume

/-! # Geometric low-radius volume from the checked cover and actual small-ball volumes -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The precise pointwise regularity premise produces a genuine volume tail.
No covering, ball-volume or desired moment inequality is supplied as input. -/
theorem closedPast_small_radius_volume_le
    (hdim : Module.finrank ℝ E = 4) {η c Y : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hc : 0 < c)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} (R : ℝ≥0) (hR : 0 < (R : ℝ)) (p : M)
    (hK : IsEvolvingHeatKernel S.base.metric (-2 * (R : ℝ) ^ 2) 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (-2 * (R : ℝ) ^ 2) 0)
    (hflow : Ioo (-2 * (R : ℝ) ^ 2) 0 ⊆ D.regular)
    (hcarrier : Icc (-2 * (R : ℝ) ^ 2) 0 ⊆ D.carrier)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (-(R : ℝ) ^ 2) 0 p)
    (hregularity : ∀ z ∈ kernelParabolicBall hK (p, 0) R, ∀ u ∈ Ioo (0 : ℝ) (η * (R : ℝ)),
      ((IsAlmostSelfsimilar S K z.2 η u z.1 ∧
          IsStronglySplit S.base.metric K z.2 η u z.1 3) ∨
        (IsAlmostSelfsimilar S K z.2 η u z.1 ∧
          IsScaleNormalizedAlmostStatic S K z.2 η u z.1 ∧
          IsStronglySplit S.base.metric K z.2 η u z.1 1)) →
        ENNReal.ofReal (c * u) ≤ curvatureRadius S z.1 z.2)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (c * η * (R : ℝ) / 2)) :
    riemannianSpacetimeMeasure (S.base.metric 0) S.base.metric (-(R : ℝ) ^ 2) 0
      (closedPastKernelMomentRegion R hK p ∩
        {z | curvatureRadius S z.2 z.1 ≤ ENNReal.ofReal s}) ≤
      ENNReal.ofReal (2 * closedPastCoarseVolumeConstant * strongStratificationCoverConstant 4 Y η *
        (2 * s / (c * (R : ℝ))) ^ (4 - η) * (R : ℝ) ^ 6) := by
  classical
  let τ := Real.toNNReal (2 * s / (c * (R : ℝ)))
  let ρ := τ * R
  let μ := riemannianSpacetimeMeasure (S.base.metric 0) S.base.metric (-(R : ℝ) ^ 2) 0
  let Q := closedPastLowRadiusSet S R hK p s
  let U := closedPastKernelMomentRegion R hK p ∩
    {z | curvatureRadius S z.2 z.1 ≤ ENNReal.ofReal s}
  obtain ⟨u, hu, hcard, hcover⟩ := closedPast_low_radius_finite_cover hdim hη hc
    S hS R hR p hK hg hflow hcarrier hN hregularity hs
  have htau : 0 < 2 * s / (c * (R : ℝ)) :=
    div_pos (mul_pos zero_lt_two hs.1) (mul_pos hc hR)
  have hτcoe : (τ : ℝ) = 2 * s / (c * (R : ℝ)) := Real.coe_toNNReal _ htau.le
  have hτpos : 0 < (τ : ℝ) := by rw [hτcoe]; exact htau
  have hτhalf : (τ : ℝ) < 1 / 2 := by
    rw [hτcoe]
    have hh := (div_lt_iff₀ (mul_pos hc hR)).mpr
      (by nlinarith [hs.2] : 2 * s < η * (c * (R : ℝ)))
    exact hh.trans hη.2
  have hρ : 0 < (ρ : ℝ) := mul_pos hτpos hR
  have hρR : (ρ : ℝ) ≤ (R : ℝ) / 2 := by
    change (τ : ℝ) * (R : ℝ) ≤ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hτhalf.le) R.coe_nonneg]
  have hballs (z : M × ℝ) (hz : z ∈ u) :
      μ (closedPastClippedKernelBall R hK z ρ) ≤
        ENNReal.ofReal (2 * closedPastCoarseVolumeConstant * (ρ : ℝ) ^ 6) :=
    closedPast_clipped_ball_volume_le hdim S hS R hK hg hflow hcarrier
      z (hu hz).1.1 ρ hρ hρR
  have hsub : U ⊆ ⋃ z ∈ u, closedPastClippedKernelBall R hK z ρ := by
    intro z hz
    have hzQ : (z.2, z.1) ∈ Q := hz
    rcases mem_iUnion₂.mp (hcover hzQ) with ⟨w, hw, hh⟩
    exact mem_iUnion₂.mpr ⟨w, hw, ⟨hz.1.1, hh⟩⟩
  have hW : 0 ≤ 2 * closedPastCoarseVolumeConstant * (ρ : ℝ) ^ 6 :=
    mul_nonneg (mul_nonneg zero_le_two closedPastCoarseVolumeConstant_pos.le)
      (pow_nonneg ρ.coe_nonneg _)
  have hfinite : μ U ≤ ENNReal.ofReal ((u.card : ℝ) *
      (2 * closedPastCoarseVolumeConstant * (ρ : ℝ) ^ 6)) := by
    calc
      μ U ≤ μ (⋃ z ∈ u, closedPastClippedKernelBall R hK z ρ) := measure_mono hsub
      _ ≤ ∑ z ∈ u, μ (closedPastClippedKernelBall R hK z ρ) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ u, ENNReal.ofReal (2 * closedPastCoarseVolumeConstant * (ρ : ℝ) ^ 6) :=
        Finset.sum_le_sum hballs
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg u.card),
          ENNReal.ofReal_natCast]
  have hcount := mul_le_mul_of_nonneg_right hcard hW
  apply hfinite.trans
  apply (ENNReal.ofReal_le_ofReal hcount).trans_eq
  congr 1
  have hid : (τ : ℝ) ^ (-2 - η) * (ρ : ℝ) ^ 6 = (τ : ℝ) ^ (4 - η) * (R : ℝ) ^ 6 := by
    change (τ : ℝ) ^ (-2 - η) * ((τ : ℝ) * (R : ℝ)) ^ 6 = _
    rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hτpos]
    congr 2
    ring
  calc
    _ = 2 * closedPastCoarseVolumeConstant * strongStratificationCoverConstant 4 Y η *
        ((τ : ℝ) ^ (-2 - η) * (ρ : ℝ) ^ 6) := by ring
    _ = _ := by rw [hid, hτcoe]; ring

end RicciFlow.VolumeDichotomy

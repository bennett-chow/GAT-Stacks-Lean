/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentTailSmall
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentVolume
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentScale

/-! # The geometric radius-volume tail on every physical scale below R -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

/-- Chosen before the flow and physical radius; the two terms pay small and coarse scales. -/
def closedPastRadiusTailConstant (Y η c : ℝ) : ℝ :=
  2 * closedPastCoarseVolumeConstant * strongStratificationCoverConstant 4 Y η * (2 / c) ^ (4 - η) +
    closedPastCoarseVolumeConstant * (c * η / 2) ^ (-(4 - η))

theorem closedPastRadiusTailConstant_nonneg (Y : ℝ) {η c : ℝ}
    (hη : 0 < η) (hc : 0 < c) : 0 ≤ closedPastRadiusTailConstant Y η c := by
  have hC := strongStratificationCoverConstant_pos 4 Y hη
  have hB := closedPastCoarseVolumeConstant_pos
  unfold closedPastRadiusTailConstant
  positivity

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Genuine radius-tail volume, derived from native covering and volume
producers under only the displayed normalized geometric regularity premise. -/
theorem closedPast_radius_sublevel_volume_le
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
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (R : ℝ)) :
    riemannianSpacetimeMeasure (S.base.metric 0) S.base.metric (-(R : ℝ) ^ 2) 0
      (closedPastKernelMomentRegion R hK p ∩
        {z | curvatureRadius S z.2 z.1 ≤ ENNReal.ofReal s}) ≤
      ENNReal.ofReal (closedPastRadiusTailConstant Y η c * (R : ℝ) ^ (2 + η) * s ^ (4 - η)) := by
  let A₀ := 2 * closedPastCoarseVolumeConstant * strongStratificationCoverConstant 4 Y η *
    (2 / c) ^ (4 - η)
  let A₁ := closedPastCoarseVolumeConstant * (c * η / 2) ^ (-(4 - η))
  have hB := closedPastCoarseVolumeConstant_pos
  have hηpos := hη.1
  have hA₀ : 0 ≤ A₀ := by
    have hC := strongStratificationCoverConstant_pos 4 Y hη.1
    dsimp [A₀]
    positivity
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hsum : closedPastRadiusTailConstant Y η c = A₀ + A₁ := rfl
  by_cases hsmall : s < c * η * (R : ℝ) / 2
  · have hb := closedPast_small_radius_volume_le hdim hη hc S hS R hR p hK hg hflow
      hcarrier hN hregularity ⟨hs.1, hsmall⟩
    have hid := closedPast_small_tail_scale hR hs.1 hc (a := 4 - η)
    have hexp : (6 : ℝ) - (4 - η) = 2 + η := by ring
    rw [hexp] at hid
    have he : 2 * closedPastCoarseVolumeConstant * strongStratificationCoverConstant 4 Y η *
        (2 * s / (c * (R : ℝ))) ^ (4 - η) * (R : ℝ) ^ 6 = A₀ * (R : ℝ) ^ (2 + η) * s ^ (4 - η) := by
      calc
        _ = (2 * closedPastCoarseVolumeConstant * strongStratificationCoverConstant 4 Y η) *
          ((2 * s / (c * (R : ℝ))) ^ (4 - η) * (R : ℝ) ^ 6) := by ring
        _ = _ := by rw [hid]; dsimp [A₀]; ring
    rw [he] at hb
    apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hsum]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₁)
        (Real.rpow_nonneg R.coe_nonneg _)) (Real.rpow_nonneg hs.1.le _)
  · have hb := closedPast_moment_region_volume_le hdim S hS K R hR p hK hg hflow hcarrier
    have hm := (measure_mono (inter_subset_left :
      closedPastKernelMomentRegion R hK p ∩ {z | curvatureRadius S z.2 z.1 ≤ ENNReal.ofReal s} ⊆
        closedPastKernelMomentRegion R hK p)).trans hb
    have hslo : (c * η / 2) * (R : ℝ) ≤ s := by nlinarith [le_of_not_gt hsmall]
    have hn := closedPast_coarse_tail_scale hR (by positivity : 0 < c * η / 2)
      (by linarith [hη.2] : 0 ≤ 4 - η) closedPastCoarseVolumeConstant_pos.le hslo
    have hexp : (6 : ℝ) - (4 - η) = 2 + η := by ring
    rw [hexp] at hn
    apply hm.trans (ENNReal.ofReal_le_ofReal (hn.trans ?_))
    rw [hsum]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₀)
        (Real.rpow_nonneg R.coe_nonneg _)) (Real.rpow_nonneg hs.1.le _)

end RicciFlow.VolumeDichotomy

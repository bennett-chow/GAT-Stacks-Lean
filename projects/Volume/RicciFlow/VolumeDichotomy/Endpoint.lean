/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Proposed
import RicciFlow.VolumeDichotomy.GaussianMoment
import RicciFlow.VolumeDichotomy.GaussianSublevel
import RicciFlow.VolumeDichotomy.PartitionIdentity
import RicciFlow.VolumeDichotomy.PotentialBalls
import RicciFlow.VolumeDichotomy.ScalarError

/-! # The quadratic-volume implication of §1

A uniform positive scalar lower bound, the single-slice moment and the
calibrated weight on one normalized shrinker imply quadratic volume at all
centers. The proof derives the partition identity in transpose form and all
the estimates between the moment and the volume bound inside Lean.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The analytic endpoint for a fixed shrinker. All three geometric inputs
are stated independently of the conclusion and refer to the same metric. -/
theorem quadratic_of_calibration_and_moment [ConnectedSpace M]
    (h : normalizedGradientRicciSoliton g f)
    (hpositive : ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ metricScalarAt g x)
    (hmoment : LiWangMomentStatement g f) (hcal : CalibrationStatement g f) :
    ∀ o : M, AtMostQuadraticVolume g o := by
  let μ := riemannianVolumeMeasure I M g
  let S := metricScalarAt g
  obtain ⟨m, hm, hlow⟩ := hpositive
  obtain ⟨F, _, p, η, c, C, a, hw, hη, hη1, ha, hweights⟩ := hcal
  let ε := min p (1 - η) / 2
  have hmin : 0 < min p (1 - η) := lt_min hw.p_pos (sub_pos.mpr hη1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεp : ε < p := by dsimp [ε]; linarith [min_le_left p (1 - η)]
  have hεη : ε ≤ 1 - η := by dsimp [ε]; linarith [min_le_right p (1 - η)]
  have hε1 := hεp.trans hw.p_lt_one
  have hS (x : M) : 0 ≤ S x := hm.le.trans (hlow x)
  have hF (x : M) : 0 ≤ F x := hw.c_pos.le.trans (hw.lower x)
  have hf := normalizedGradientRicciSoliton_potential_nonneg h
  obtain ⟨L, hL, hmoment'⟩ := hmoment ε hε hε1
  obtain ⟨D, hD, hgauss⟩ := gaussian_moment_of_sublevel_moment μ (f : M → ℝ)
    (fun x => S x ^ (2 - ε)) f.contMDiff.continuous.measurable hf
    (fun x => Real.rpow_nonneg (hS x) _) hε hε1 hL hmoment'
  obtain ⟨K, hK, hdom⟩ := scalar_weight_le_moment S F hw hm hlow hεp
  let stage := partitionStage_of_gaussian_moments (μ := μ) (S := S) (by linarith : 1 ≤ a)
    hf (fun t ht => (hweights t ht).1) (fun t ht => (hweights t ht).2.2.2.1)
    (fun t ht => (hweights t ht).2.2.1) (fun t ht => (hweights t ht).2.1)
  obtain ⟨B, hB, hZ⟩ := partitionFunction_linear_bound μ (f : M → ℝ) S F stage
    (by linarith) hw.C_pos.le (by positivity : 0 ≤ 2 * K * D) hη hεη
    (fun t ht => (hweights t (by linarith)).2.2.2.2) (fun t ht => by
      have hg := hgauss t (by linarith)
      have hi := hweights t (by linarith)
      exact partitionScalarError_le_of_gaussian_moment μ (f : M → ℝ) S F
        (by linarith) hK.le hS hF hdom hi.1 hi.2.2.1 hg.1 hg.2)
  obtain ⟨hv⟩ := potentialVolumeStage_of_partition_linear g (f : M → ℝ) F
    hw.c_pos hw.lower hB (fun t ht => (hweights t (by linarith)).1) hZ
    (ball_subset_potential_sublevel h)
  exact quadratic_of_potential_volume_stage g _ hv

end RicciFlow.VolumeDichotomy

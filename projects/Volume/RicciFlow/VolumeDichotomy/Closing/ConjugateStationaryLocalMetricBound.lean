/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryMetricCalibration
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryLocalTubeTransfer

/-! # The intrinsic potential bound from local tubes on the same metric chart -/

noncomputable section
open Set Metric MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Local ordinary spatial tube volume, actual intrinsic calibration and actual
regular germs imply a uniform bound for the same potential on the smaller
regular coordinate ball. No global finite tube or supplied field bound is used. -/
theorem exists_intrinsic_potential_bound_of_local_cubic_tubes
    (g : SmoothRiemannianMetric I M) (α : M) {S : Set V}
    {C δ R Ri Ro τ W : ℝ} {c : V}
    (hδ : 0 < δ) (hR : 0 < R) (hτ : 0 < τ)
    (inner : R ≤ Ri) (margin : Ri + δ ≤ Ro)
    (inside : closedBall c R ⊆ chartTargetEuclid (I := I) α)
    (tube : ∀ r, 0 < r → r < δ → volume (thickening r S ∩ ball c Ro) < ⊤ ∧
      volume.real (thickening r S ∩ ball c Ro) ≤ C * r ^ 3)
    {F : M → ℝ}
    (regular : ∀ y ∈ ball c R \ S, MDifferentiableAt I 𝓘(ℝ, ℝ) F
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
    (calibration : ∀ y ∈ ball c R \ S,
      τ * normGradSqFun g F
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ≤
      F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) - W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ ball c R \ S,
      ‖F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ ≤ B := by
  let S0 := S ∩ closedBall c Ri
  have tube0 := cubic_tubes_of_local_tubes_after_clipping
    (volume : Measure V) S c margin tube
  have same := ball_sdiff_clipped_set_eq S c inner
  have regular0 : ∀ y ∈ ball c R \ S0, MDifferentiableAt I 𝓘(ℝ, ℝ) F
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
    intro y hy
    exact regular y (by simpa only [S0, same] using hy)
  have calibration0 : ∀ y ∈ ball c R \ S0,
      τ * normGradSqFun g F
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ≤
      F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) - W := by
    intro y hy
    exact calibration y (by simpa only [S0, same] using hy)
  obtain ⟨B, hB, bound⟩ :=
    exists_metric_regular_potential_bound_of_intrinsic_calibration
      (F := F) (W := W) g α hδ tube0 hR hτ inside regular0 calibration0
  refine ⟨B, hB, ?_⟩
  intro y hy
  exact bound y (by simpa only [S0, same] using hy)

end RicciFlow.VolumeDichotomy.Closing

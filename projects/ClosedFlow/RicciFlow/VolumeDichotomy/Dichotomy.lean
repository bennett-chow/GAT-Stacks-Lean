/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.AVR
import RicciFlow.VolumeDichotomy.BallMoment
import RicciFlow.VolumeDichotomy.Endpoint

/-! # Conditional assembly of the volume dichotomy

The literature inputs for a fixed normalized shrinker are the existence of a
finite volume-ratio limit at one center and Li–Wang's single-slice ball moment.
The two zero-AVR implications below are project-owned proof obligations.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Under the two published inputs, it suffices to prove strict uniform scalar
positivity and the manuscript's calibration on the zero-ratio branch. -/
theorem volumeDichotomy_of_zero_avr_estimates
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : FourDimensionalShrinker g f)
    (havr : ∃ (o : M) (L : ℝ), BallVolumeRatioLimit g o L)
    (hball : LiWangBallMomentStatement g f)
    (hscalar : (∀ o, BallVolumeRatioLimit g o 0) →
      ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ metricScalarAt g x)
    (hcal : (∀ o, BallVolumeRatioLimit g o 0) → CalibrationStatement g f) :
    VolumeDichotomyConclusion g := by
  let := h.connected
  obtain ⟨o, L, hlim⟩ := havr
  have hall := ballVolumeRatioLimit_all_centers h.normalized hlim
  have hL : 0 ≤ L := ge_of_tendsto' hlim (fun r => div_nonneg ENNReal.toReal_nonneg (by positivity))
  rcases hL.eq_or_lt with heq | hpos
  · subst L
    have hmoment := liWangMoment_of_ballMoment g f h.normalized h.dimension hball
    exact fun p => Or.inr (quadratic_of_calibration_and_moment h.normalized
      (hscalar hall) hmoment (hcal hall) p)
  · exact fun p => Or.inl ⟨shrinker_ball_volume_ne_top h.normalized p, L, hpos, hall p⟩

end RicciFlow.VolumeDichotomy

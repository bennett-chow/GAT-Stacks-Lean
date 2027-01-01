/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.BallSublevelComparison
import RicciFlow.Geometry.Measure.BallVolumeLimit

/-! # Potential-volume and actual ball-volume limits in dimension four

These are limits at infinity for actual metric balls. They do not use the
infimum-over-all-radii definition reserved for Bishop-Gromov comparison.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At a potential minimizer, a quadratic potential-volume coefficient `L`
gives the actual quartic ball-volume coefficient `L/16`. -/
theorem normalizedGradientRicciSoliton_ball_volume_limit_of_sublevel_limit_at_minimizer
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) {o : M}
    (ho : IsMinOn (f : M → ℝ) univ o) {L : ℝ}
    (hV : Tendsto (fun s =>
      (riemannianVolumeMeasure (I := I) (M := M) g).real {x | f x < s} / s ^ 2)
      atTop (𝓝 L)) :
    Tendsto (fun r =>
      (riemannianVolumeMeasure (I := I) (M := M) g).real (riemannianBallOf g o r) / r ^ 4)
      atTop (𝓝 (L / 16)) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let V : ℝ → ℝ := fun s => μ.real {x | f x < s}
  let B : ℝ → ℝ := fun r => μ.real (riemannianBallOf g o r)
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  have hlo : Tendsto (fun r => V ((r - 20) ^ 2 / 4) / r ^ 4) atTop (𝓝 (L / 16)) := by
    convert RicciFlow.Analysis.tendsto_power_profile_shifted_square 2 hV (-20) using 1
    norm_num [V, sub_eq_add_neg]
  have hhi : Tendsto (fun r => V ((r + Real.sqrt 8) ^ 2 / 4) / r ^ 4)
      atTop (𝓝 (L / 16)) := by
    convert RicciFlow.Analysis.tendsto_power_profile_shifted_square 2 hV (Real.sqrt 8) using 1
    norm_num [V]
  have hbounds : ∀ᶠ r : ℝ in atTop,
      V ((r - 20) ^ 2 / 4) / r ^ 4 ≤ B r / r ^ 4 ∧
      B r / r ^ 4 ≤ V ((r + Real.sqrt 8) ^ 2 / 4) / r ^ 4 := by
    filter_upwards [eventually_gt_atTop (20 : ℝ)] with r hr
    have hb := normalizedGradientRicciSoliton_ball_volume_sublevel_bounds hsol ho
      (show 5 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) < r by norm_num at ⊢; exact hr)
    norm_num only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hb
    exact ⟨div_le_div_of_nonneg_right hb.1 (by positivity),
      div_le_div_of_nonneg_right hb.2 (by positivity)⟩
  exact hlo.squeeze' hhi (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- The potential-volume coefficient determines the actual ball-volume
limit at every basepoint. No Ricci-curvature sign is assumed. -/
theorem normalizedGradientRicciSoliton_ball_volume_limit_of_sublevel_limit
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) (p : M) {L : ℝ}
    (hV : Tendsto (fun s =>
      (riemannianVolumeMeasure (I := I) (M := M) g).real {x | f x < s} / s ^ 2)
      atTop (𝓝 L)) :
    Tendsto (fun r =>
      (riemannianVolumeMeasure (I := I) (M := M) g).real (riemannianBallOf g p r) / r ^ 4)
      atTop (𝓝 (L / 16)) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  obtain ⟨o, ho⟩ := normalizedGradientRicciSoliton_exists_potential_minimizer hsol
  exact tendsto_riemannianBallOf_measure_real_div_pow_of_center g _ o p 4
    (normalizedGradientRicciSoliton_volume_ball_ne_top hsol o)
    (normalizedGradientRicciSoliton_ball_volume_limit_of_sublevel_limit_at_minimizer hsol ho hV)

end DifferentialGeometry.Geometry

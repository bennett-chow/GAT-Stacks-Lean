/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.SublevelFlux
import RicciFlow.Geometry.Metric.RicciSoliton.PotentialVolumeLimit
import RicciFlow.Analysis.Calculus.SublevelVolumeLimit
import DifferentialGeometry.Geometry.Metric.RicciSoliton.MunteanuWang
import DifferentialGeometry.Geometry.Comparison.Volume.Model

/-! # Existence of the actual asymptotic volume ratio in dimension four

The shrinker identities imply existence without a linear scalar-mass bound.
The conclusion is a genuine limit at infinity of actual normalized ball volumes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual sublevel-volume ratio has a nonnegative finite limit, without
any additional scalar-curvature growth assumption. -/
theorem normalizedGradientRicciSoliton_exists_sublevel_quadratic_limit
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun s =>
      (riemannianVolumeMeasure (I := I) (M := M) g).real {x | f x < s} / s ^ 2)
      atTop (𝓝 L) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let V : ℝ → ℝ := fun s => μ.real {x | f x < s}
  let S : ℝ → ℝ := fun s => ∫ x in {x | f x < s}, metricScalarAt g x ∂μ
  apply RicciFlow.Analysis.SublevelVolume.exists_quadratic_limit_of_flux
    (V := V) (S := S) (b := 5) (by norm_num)
  · intro a c hba hac
    apply normalizedGradientRicciSoliton_absolutelyContinuous_sublevelVolume (n := 3) hsol
      (by norm_num; linarith) hac
  · intro a c hba hac
    apply normalizedGradientRicciSoliton_absolutelyContinuous_sublevelScalarMass (n := 3) hsol
      (by norm_num; linarith) hac
  · intro s _
    exact integral_nonneg (normalizedGradientRicciSoliton_scalar_nonneg hsol)
  · intro s _
    have hc := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap hsol
      (normalizedGradientRicciSoliton_potential_isProperMap hsol) s
    have hi := normalizedGradientRicciSoliton_integral_scalar_le_rank_half_mul_volume_on_lt_sublevel
      hsol s hc
    norm_num only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hi
    exact hi
  · have hf := normalizedGradientRicciSoliton_ae_sublevel_flux (n := 3) hsol
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at hf
    filter_upwards [hf] with s hs hbs
    exact hs (by linarith)

/-- A single nonnegative asymptotic volume ratio works at every basepoint;
the potential-sublevel coefficient is exactly sixteen times the Euclidean
unit-ball volume times this ratio. -/
theorem normalizedGradientRicciSoliton_exists_asymptotic_volume_ratio
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) :
    ∃ α : ℝ, 0 ≤ α ∧
      (∀ p : M, Tendsto (fun r =>
        (riemannianVolumeMeasure (I := I) (M := M) g).real (riemannianBallOf g p r) /
          (euclideanUnitBallVolume 4 * r ^ 4)) atTop (𝓝 α)) ∧
      Tendsto (fun s =>
        (riemannianVolumeMeasure (I := I) (M := M) g).real {x | f x < s} / s ^ 2)
        atTop (𝓝 (16 * euclideanUnitBallVolume 4 * α)) := by
  obtain ⟨L, hL0, hV⟩ := normalizedGradientRicciSoliton_exists_sublevel_quadratic_limit hsol
  have hω := euclideanUnitBallVolume_pos 4
  refine ⟨L / (16 * euclideanUnitBallVolume 4), div_nonneg hL0 (by positivity), ?_, ?_⟩
  · intro p
    have hball := normalizedGradientRicciSoliton_ball_volume_limit_of_sublevel_limit hsol p hV
    have h := hball.div_const (euclideanUnitBallVolume 4)
    convert h using 1 <;> simp only [div_div, mul_comm]
  · convert hV using 1
    congr 1
    field_simp

end DifferentialGeometry.Geometry

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGaussianRetention

/-! Retain the Gaussian factor through actual slice isometries and native
intrinsic slice limits. The row realization is an exact measure equation. -/
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- Replacing a source probability by an actual isometric realization preserves
its intrinsic extended Gromov--W₁ distance to any third probability. -/
theorem tangent_gromovWassersteinOne_eq_of_isometry_map
    {X A T : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace A] [CompleteSpace A] [SeparableSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : ProbabilityMeasure X) (ρ : ProbabilityMeasure A) (ξ : ProbabilityMeasure T)
    (e : X ≃ᵢ A) (hrow : ProbabilityMeasure.map μ e = ρ) :
    ProbabilityMeasure.gromovWassersteinOne μ ξ =
      ProbabilityMeasure.gromovWassersteinOne ρ ξ := by
  have hz := ProbabilityMeasure.gromovWassersteinOne_eq_zero_of_isometry_map_eq μ ρ
    e.isometry hrow
  have hz' : ProbabilityMeasure.gromovWassersteinOne ρ μ = 0 := by
    rw [ProbabilityMeasure.gromovWassersteinOne_comm, hz]
  apply le_antisymm
  · simpa only [hz, zero_add] using
      ProbabilityMeasure.gromovWassersteinOne_triangle μ ρ ξ
  · simpa only [hz', zero_add] using
      ProbabilityMeasure.gromovWassersteinOne_triangle ρ μ ξ

/-- If actual split rows converge to a full-support native tangent slice while
their first factors converge, the tangent slice is genuinely isometric to the
first-factor limit times the Gaussian real line. -/
theorem exists_tangentGaussian_isometryEquiv_of_realized_common_limit
    {X A : ℕ → Type u}
    [∀ n, MetricSpace (X n)] [∀ n, CompleteSpace (X n)] [∀ n, SeparableSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    [∀ n, MetricSpace (A n)] [∀ n, CompleteSpace (A n)] [∀ n, SeparableSpace (A n)]
    [∀ n, MeasurableSpace (A n)] [∀ n, BorelSpace (A n)]
    {Y T : Type u} [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace T] [CompleteSpace T] [SeparableSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : ∀ n, ProbabilityMeasure (X n)) (ρ : ∀ n, ProbabilityMeasure (A n))
    (ν : ProbabilityMeasure Y) (ξ : ProbabilityMeasure T)
    [(ν : Measure Y).IsOpenPosMeasure] [(ξ : Measure T).IsOpenPosMeasure]
    {τ : ℝ≥0} (hτ : 0 < τ)
    (e : ∀ n, WithLp 2 (X n × ℝ) ≃ᵢ A n)
    (hrow : ∀ n, ProbabilityMeasure.map (tangentProductProbability (μ n) (tangentLineGaussian τ))
      (e n) = ρ n)
    (hν : Tendsto (fun n => ProbabilityMeasure.gromovWassersteinOne (μ n) ν) atTop (𝓝 0))
    (hξ : Tendsto (fun n => ProbabilityMeasure.gromovWassersteinOne (ρ n) ξ) atTop (𝓝 0)) :
    ∃ e : WithLp 2 (Y × ℝ) ≃ᵢ T,
      ProbabilityMeasure.map (tangentProductProbability ν (tangentLineGaussian τ)) e = ξ := by
  let _ : (tangentLineGaussian τ : Measure ℝ).IsOpenPosMeasure :=
    tangentLineGaussian_isOpenPosMeasure hτ
  apply exists_tangentProduct_isometryEquiv_of_common_limit μ ν (tangentLineGaussian τ) ξ hν
  have he : (fun n => ProbabilityMeasure.gromovWassersteinOne
      (tangentProductProbability (μ n) (tangentLineGaussian τ)) ξ) =
      (fun n => ProbabilityMeasure.gromovWassersteinOne (ρ n) ξ) := by
    funext n
    exact tangent_gromovWassersteinOne_eq_of_isometry_map _ _ _ (e n) (hrow n)
  rw [he]
  exact hξ

end RicciFlow.VolumeDichotomy

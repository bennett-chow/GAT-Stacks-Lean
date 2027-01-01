/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGaussianRetention
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientUniverse

/-! Exact support identification from actual split row equations.
This applies to the based support factor and the native pointed-past slice,
using their actual isometric inclusions into the original ambient slice. -/
noncomputable section
open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

-- Keep the primary ENNReal order instance during ambient transport reduction.
set_option backward.isDefEq.respectTransparency true in
/-- Two full-support row laws with identical pushforward into an actual common
ambient identify the Gaussian product with the entire based ambient slice.
No spectral, support-isometry, or convergence hypothesis is imposed. -/
theorem exists_gaussianSplit_isometryEquiv_of_common_ambient_rows
    {X Y : Type u} {A : Type v}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (μ : ProbabilityMeasure X) (ρ : ProbabilityMeasure Y)
    [(μ : Measure X).IsOpenPosMeasure] [(ρ : Measure Y).IsOpenPosMeasure]
    {τ : ℝ≥0} (hτ : 0 < τ)
    (i : WithLp 2 (X × ℝ) → A) (j : Y → A) (hi : Isometry i) (hj : Isometry j)
    (hrow : ProbabilityMeasure.map (tangentProductProbability μ (tangentLineGaussian τ)) i =
      ProbabilityMeasure.map ρ j) :
    ∃ e : WithLp 2 (X × ℝ) ≃ᵢ Y,
      ProbabilityMeasure.map (tangentProductProbability μ (tangentLineGaussian τ)) e = ρ := by
  let _ : (tangentLineGaussian τ : Measure ℝ).IsOpenPosMeasure :=
    tangentLineGaussian_isOpenPosMeasure hτ
  let _ : (tangentProductProbability μ (tangentLineGaussian τ) :
      Measure (WithLp 2 (X × ℝ))).IsOpenPosMeasure :=
    tangentProductProbability_isOpenPosMeasure μ (tangentLineGaussian τ)
  have hz : ProbabilityMeasure.gromovWassersteinOne
      (tangentProductProbability μ (tangentLineGaussian τ)) ρ = 0 := by
    apply le_antisymm _ bot_le
    change ProbabilityMeasure.gromovWassersteinOne
      (tangentProductProbability μ (tangentLineGaussian τ)) ρ ≤ (0 : ℝ≥0∞)
    have h := ProbabilityMeasure.gromovWassersteinOne_le_of_isometries_any_universe
      (tangentProductProbability μ (tangentLineGaussian τ)) ρ hi hj
    simpa only [hrow, ProbabilityMeasure.wassersteinOnePrimal_self] using h
  exact (ProbabilityMeasure.gromovWassersteinOne_eq_zero_iff_isometryEquiv _ _).mp hz

end RicciFlow.VolumeDichotomy

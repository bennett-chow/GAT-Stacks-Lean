/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionSpatialSmoothing
import RicciFlow.Analysis.FunctionalAnalysis.HolderEvaluation
import RicciFlow.Analysis.FunctionalAnalysis.ClosedGraphLift
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Bounded local Hölder realization of the exhaustion heat operator

Closed graph lifting gives a bounded local Hölder operator whose pointwise
values are exactly the smooth representative of the actual L² heat evolution.
The chart restriction and finite local volume are derived from the metric.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology BoundedContinuousFunction
attribute [local instance] Measure.Subtype.measureSpace
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Schauder
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ (MorseModel (m + 1))))

private theorem finiteVolumeSubtype {W : Set V} (hW : IsOpen W)
    (hWc : IsCompact (closure W)) : IsFiniteMeasure (volume : Measure W) := by
  constructor
  rw [Measure.Subtype.volume_def, comap_subtype_coe_apply hW.measurableSet,
    Set.image_univ, Subtype.range_coe]
  exact lt_of_le_of_lt (measure_mono subset_closure) hWc.measure_lt_top

private def heatChartRestriction (a : M) {W : Set V} (hW : IsOpen W)
    (hWc : IsCompact (closure W))
    (hWT : closure W ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (t : ℝ) : L2 →L[ℝ] Lp ℝ 2 (volume : Measure W) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (Subtype.val : W → V)
    (measurePreserving_subtype_coe hW.measurableSet)).toContinuousLinearMap.comp
      ((chartRestrictionLp g a hW.measurableSet hWc hWT 2).comp
        (regularExhaustionHeatSemigroup I g t))

private theorem heatChartRestriction_coeFn (a : M) {W : Set V} (hW : IsOpen W)
    (hWc : IsCompact (closure W))
    (hWT : closure W ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (t : ℝ) (F : L2) :
    (heatChartRestriction I g a hW hWc hWT t F : W → ℝ) =ᵐ[volume]
      fun z => regularExhaustionHeatSemigroup I g t F
        ((extChartAt I a).symm ((toEuclidean (E := MorseModel (m + 1))).symm z)) := by
  have h₁ := Lp.coeFn_compMeasurePreserving
    (chartRestrictionLp g a hW.measurableSet hWc hWT 2 (regularExhaustionHeatSemigroup I g t F))
    (measurePreserving_subtype_coe hW.measurableSet)
  have h₂ := (ae_restrict_iff_subtype hW.measurableSet).mp
    (chartRestrictionLp_coeFn g a hW.measurableSet hWc hWT 2
      (regularExhaustionHeatSemigroup I g t F))
  exact h₁.trans h₂

theorem regularExhaustionHeat_holderLift (a : M) {Ω W : Set V}
    (hΩ : IsOpen Ω) (hWT : closure W ⊆ Ω)
    (hΩT : Ω ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hW : IsOpen W) (hWc : IsCompact (closure W)) (hWv : Convex ℝ W)
    (t : ℝ) (ht : 0 < t) :
    ∃ R : L2 →L[ℝ] BoundedHolderSpace (X := W) (F := ℝ) 1,
      ∀ F : L2, ∀ z : W, R F z = regularExhaustionSmoothHeat I g t ht F
        ((extChartAt I a).symm ((toEuclidean (E := MorseModel (m + 1))).symm z)) := by
  let : IsFiniteMeasure (volume : Measure W) := finiteVolumeSubtype hW hWc
  let : (volume : Measure W).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume hW.isOpenEmbedding_subtypeVal
  let T := heatChartRestriction I g a hW hWc (hWT.trans hΩT) t
  let B := boundedHolderSpaceToBoundedContinuousFunction (X := W) (F := ℝ) 1 zero_lt_one
  let A := (BoundedContinuousFunction.toLp 2 (volume : Measure W) ℝ).comp B
  have hinj : Function.Injective A := by
    intro f k h
    have hB : B f = B k := BoundedContinuousFunction.toLp_injective volume h
    apply boundedHolderSpace_ext
    intro z
    exact congrArg (fun q : W →ᵇ ℝ => q z) hB
  have hrange : T.range ≤ A.range := by
    rintro _ ⟨F, rfl⟩
    let v : V → ℝ := fun z => regularExhaustionSmoothHeat I g t ht F
      ((extChartAt I a).symm ((toEuclidean (E := MorseModel (m + 1))).symm z))
    have hv : ContDiffOn ℝ ∞ v Ω :=
      ((regularExhaustionSmoothHeat I g t ht F).contMDiff.comp_contMDiffOn
        ((Laplacian.MetricExtension.contMDiffOn_chart_symm a).mono hΩT)).contDiffOn
    let f : BoundedHolderSpace (X := W) (F := ℝ) 1 :=
      ⟨fun z => v z, isBoundedHolder_restriction_of_smooth hΩ hWv hWc hWT hv⟩
    refine ⟨f, Lp.ext ?_⟩
    have hae := (ae_restrict_iff_subtype hW.measurableSet).mp
      (ae_chartInverse_of_ae g a hW.measurableSet hWc (hWT.trans hΩT)
        (regularExhaustionSmoothHeat_ae I g t ht F))
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (μ := volume) (p := 2) (𝕜 := ℝ) (B f),
      hae, heatChartRestriction_coeFn I g a hW hWc (hWT.trans hΩT) t F] with z h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  obtain ⟨R, hR, _⟩ := T.exists_unique_lift_of_range_le A hinj hrange
  refine ⟨R, ?_⟩
  intro F z
  have ha : (R F : W → ℝ) =ᵐ[volume] fun q => regularExhaustionSmoothHeat I g t ht F
      ((extChartAt I a).symm ((toEuclidean (E := MorseModel (m + 1))).symm q)) := by
    have heq : A (R F) = T F := congrArg (fun L => L F) hR
    have hcoef := BoundedContinuousFunction.coeFn_toLp (μ := volume) (p := 2) (𝕜 := ℝ) (B (R F))
    change (A (R F) : W → ℝ) =ᵐ[volume] R F at hcoef
    rw [heq] at hcoef
    have hae := (ae_restrict_iff_subtype hW.measurableSet).mp
      (ae_chartInverse_of_ae g a hW.measurableSet hWc (hWT.trans hΩT)
        (regularExhaustionSmoothHeat_ae I g t ht F))
    exact hcoef.symm.trans
      ((heatChartRestriction_coeFn I g a hW hWc (hWT.trans hΩT) t F).trans (EventuallyEq.symm hae))
  have hc : Continuous (fun q : W => regularExhaustionSmoothHeat I g t ht F
      ((extChartAt I a).symm ((toEuclidean (E := MorseModel (m + 1))).symm q))) := by
    have hs := ((regularExhaustionSmoothHeat I g t ht F).contMDiff.comp_contMDiffOn
      ((Laplacian.MetricExtension.contMDiffOn_chart_symm a).mono
        (subset_closure.trans hWT |>.trans hΩT))).continuousOn
    exact continuousOn_iff_continuous_domRestrict.mp hs
  exact congrFun (Measure.eq_of_ae_eq ha (B (R F)).continuous hc) z
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

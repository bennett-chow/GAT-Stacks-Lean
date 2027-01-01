/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularExhaustionFiniteRegularity
import RicciFlow.Analysis.FunctionalAnalysis.ClosedGraphLift
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.FiniteOrder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Bounded point evaluation on finite resolvent power ranges

Finite-order Sobolev embedding and closed graph lifting realize sufficiently high
resolvent powers in bounded continuous chart functions. Their point evaluations
are bounded linear functionals on L2 and agree with every continuous representative.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology BoundedContinuousFunction
attribute [local instance] Measure.Subtype.measureSpace
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.EuclideanIteratedEmbedding
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ (MorseModel (m + 1))))

theorem regularExhaustionResolventPower_continuousLift
    (k : ℕ) (hk : (Module.finrank ℝ (MorseModel (m + 1)) : ℝ) / 2 < 2 * k)
    (a : M) {O Ω W : Set V} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOT : closure O ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hΩ : IsOpen Ω) (hΩO : closure Ω ⊆ O) (hW : IsOpen W) (hWΩ : closure W ⊆ Ω) :
    ∃ T : L2 →L[ℝ] (W →ᵇ ℝ), ∀ F : L2,
      (T F : W → ℝ) =ᵐ[volume] fun z =>
        (regularExhaustionResolvent I g 1 zero_lt_one ^ k) F
          ((extChartAt I a).symm ((toEuclidean (E := MorseModel (m + 1))).symm z)) := by
  let R := regularExhaustionResolvent I g 1 zero_lt_one
  let ψ : V → M := fun z => (extChartAt I a).symm
    ((toEuclidean (E := MorseModel (m + 1))).symm z)
  have hΩc := hOc.of_isClosed_subset isClosed_closure (hΩO.trans subset_closure)
  have hWc := hΩc.of_isClosed_subset isClosed_closure (hWΩ.trans subset_closure)
  have hWT : closure W ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a :=
    hWΩ.trans subset_closure |>.trans hΩO |>.trans subset_closure |>.trans hOT
  let : IsFiniteMeasure (volume : Measure W) := by
    constructor
    rw [Measure.Subtype.volume_def, comap_subtype_coe_apply hW.measurableSet,
      Set.image_univ, Subtype.range_coe]
    exact lt_of_le_of_lt (measure_mono subset_closure) hWc.measure_lt_top
  let : (volume : Measure W).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume hW.isOpenEmbedding_subtypeVal
  let B : L2 →L[ℝ] Lp ℝ 2 (volume : Measure W) :=
    (Lp.compMeasurePreservingₗᵢ ℝ (Subtype.val : W → V)
      (measurePreserving_subtype_coe hW.measurableSet)).toContinuousLinearMap.comp
        ((chartRestrictionLp g a hW.measurableSet hWc hWT 2).comp (R ^ k))
  have hB (F : L2) : (B F : W → ℝ) =ᵐ[volume] fun z => (R ^ k) F (ψ z) := by
    have h₁ := Lp.coeFn_compMeasurePreserving
      (chartRestrictionLp g a hW.measurableSet hWc hWT 2 ((R ^ k) F))
      (measurePreserving_subtype_coe hW.measurableSet)
    have h₂ := (ae_restrict_iff_subtype hW.measurableSet).mp
      (chartRestrictionLp_coeFn g a hW.measurableSet hWc hWT 2 ((R ^ k) F))
    exact h₁.trans h₂
  let A : (W →ᵇ ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure W) :=
    BoundedContinuousFunction.toLp 2 (volume : Measure W) ℝ
  have hA : Function.Injective A := BoundedContinuousFunction.toLp_injective volume
  have hrange : B.range ≤ A.range := by
    rintro _ ⟨F, rfl⟩
    have hreg := regularExhaustionGenerator_memWkp_power I g k a hO hOc hOT hΩ hΩO
      ((R ^ k) F) ⟨F, rfl⟩
    obtain ⟨v, hv, huv⟩ := exists_contDiffOn_ae_eq_of_memWkp_two hΩ
      (m := 0) (by simpa only [Nat.cast_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat] using hk) hreg
    obtain ⟨C, hC⟩ := hWc.exists_bound_of_continuousOn (hv.continuousOn.mono hWΩ)
    let f : W →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z => v z)
      (continuousOn_iff_continuous_domRestrict.mp (hv.continuousOn.mono (subset_closure.trans hWΩ)))
      C (fun z => hC z (subset_closure z.property))
    refine ⟨f, Lp.ext ?_⟩
    have hraw := (ae_restrict_iff_subtype hW.measurableSet).mp
      (huv.filter_mono (ae_mono (Measure.restrict_mono (subset_closure.trans hWΩ) le_rfl)))
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (μ := volume) (p := 2) (𝕜 := ℝ) f,
      hraw, hB F] with z h₁ h₂ h₃
    rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem a ((R ^ k) F)
      (subset_closure.trans hWT z.property)] at h₂
    exact h₁.trans (h₂.symm.trans h₃.symm)
  obtain ⟨T, hT, _⟩ := B.exists_unique_lift_of_range_le A hA hrange
  refine ⟨T, fun F => ?_⟩
  have hcoe := BoundedContinuousFunction.coeFn_toLp (μ := volume) (p := 2) (𝕜 := ℝ) (T F)
  have heq : A (T F) = B F := congrArg (fun L => L F) hT
  change (A (T F) : W → ℝ) =ᵐ[volume] T F at hcoe
  rw [heq] at hcoe
  exact hcoe.symm.trans (hB F)
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology BoundedContinuousFunction
attribute [local instance] Measure.Subtype.measureSpace
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ (MorseModel (m + 1))))

theorem regularExhaustionResolventPower_pointEvaluation (x : M) :
    ∃ k : ℕ, ∃ B : L2 →L[ℝ] ℝ, ∀ (F : L2) (f : M → ℝ), Continuous f →
      f =ᵐ[riemannianVolumeMeasure I M g]
        (regularExhaustionResolvent I g 1 zero_lt_one ^ k) F → B F = f x := by
  let e := toEuclidean (E := MorseModel (m + 1))
  let z := e (extChartAt I x x)
  have hzT : z ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) x :=
    ⟨extChartAt I x x, (extChartAt I x).map_source (mem_extChartAt_source x), rfl⟩
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen x) z hzT
  let O := Metric.ball z (r / 2)
  let Ω := Metric.ball z (r / 4)
  let W := Metric.ball z (r / 8)
  have hO : IsOpen O := Metric.isOpen_ball
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hW : IsOpen W := Metric.isOpen_ball
  have hOc : IsCompact (closure O) := by
    rw [closure_ball z (by positivity : (0 : ℝ) < r / 2).ne']
    exact isCompact_closedBall _ _
  have hOT : closure O ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) x := by
    rw [closure_ball z (by positivity : (0 : ℝ) < r / 2).ne']
    exact (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hrT
  have hΩO : closure Ω ⊆ O := by
    rw [closure_ball z (by positivity : (0 : ℝ) < r / 4).ne']
    exact Metric.closedBall_subset_ball (by linarith : r / 4 < r / 2)
  have hWΩ : closure W ⊆ Ω := by
    rw [closure_ball z (by positivity : (0 : ℝ) < r / 8).ne']
    exact Metric.closedBall_subset_ball (by linarith : r / 8 < r / 4)
  have hWc : IsCompact (closure W) := by
    rw [closure_ball z (by positivity : (0 : ℝ) < r / 8).ne']
    exact isCompact_closedBall _ _
  have hWT : closure W ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) x :=
    hWΩ.trans subset_closure |>.trans hΩO |>.trans subset_closure |>.trans hOT
  let k := Module.finrank ℝ (MorseModel (m + 1)) + 1
  have hk : (Module.finrank ℝ (MorseModel (m + 1)) : ℝ) / 2 < 2 * k := by
    dsimp [k]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (Module.finrank ℝ (MorseModel (m + 1)) : ℝ) by positivity]
  obtain ⟨T, hT⟩ :=
    regularExhaustionResolventPower_continuousLift I g k hk x hO hOc hOT hΩ hΩO hW hWΩ
  have hzW : z ∈ W := Metric.mem_ball_self (by positivity)
  let B := (BoundedContinuousFunction.evalCLM ℝ ⟨z, hzW⟩).comp T
  refine ⟨k, B, fun F f hf hfeq => ?_⟩
  let : (volume : Measure W).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume hW.isOpenEmbedding_subtypeVal
  have hae := (ae_restrict_iff_subtype hW.measurableSet).mp
    (ae_chartInverse_of_ae g x hW.measurableSet hWc hWT hfeq)
  have hc : Continuous (fun q : W => f ((extChartAt I x).symm (e.symm q))) :=
    continuousOn_iff_continuous_domRestrict.mp
      (hf.comp_continuousOn ((Laplacian.MetricExtension.contMDiffOn_chart_symm x).continuousOn.mono
        (subset_closure.trans hWT)))
  have heq := Measure.eq_of_ae_eq ((hT F).trans (EventuallyEq.symm hae)) (T F).continuous hc
  have he := congrFun heq ⟨z, hzW⟩
  change B F = f ((extChartAt I x).symm (e.symm (e (extChartAt I x x)))) at he
  rw [e.symm_apply_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)] at he
  exact he
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

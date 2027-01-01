/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionHolderLift

/-!
# Bounded heat evaluation and norm-continuous Riesz rows

Every positive-time heat evaluation is a bounded functional on the actual
ambient L² space. Its Riesz row represents that same evaluation, and the row
varies continuously in L² norm with the spatial point.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology BoundedContinuousFunction
attribute [local instance] Measure.Subtype.measureSpace
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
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

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem chart_ball (x : M) :
    ∃ r : ℝ, 0 < r ∧ closure (Metric.ball (toEuclidean (E := MorseModel (m + 1))
      (extChartAt I x x)) r) ⊆
        DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) x := by
  let y := toEuclidean (E := MorseModel (m + 1)) (extChartAt I x x)
  have hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) x :=
    ⟨extChartAt I x x, (extChartAt I x).map_source (mem_extChartAt_source x), rfl⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen x) y hy
  refine ⟨r / 2, by positivity, ?_⟩
  rw [closure_ball y (half_pos hr).ne']
  exact (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hsub

theorem regularExhaustionHeatPointEvaluation_bound (t : ℝ) (ht : 0 < t) (x : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : L2, ‖regularExhaustionSmoothHeat I g t ht F x‖ ≤ C * ‖F‖ := by
  let e := toEuclidean (E := MorseModel (m + 1))
  let y := e (extChartAt I x x)
  obtain ⟨r, hr, hrT⟩ := chart_ball I x
  let W := Metric.ball y r
  have hWc : IsCompact (closure W) := by
    rw [closure_ball y hr.ne']
    exact isCompact_closedBall _ _
  obtain ⟨R, hR⟩ := regularExhaustionHeat_holderLift I g x
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen x) hrT (subset_refl _)
    Metric.isOpen_ball hWc (convex_ball y r) t ht
  let z : W := ⟨y, Metric.mem_ball_self hr⟩
  refine ⟨‖R‖, norm_nonneg R, ?_⟩
  intro F
  have heq : R F z = regularExhaustionSmoothHeat I g t ht F x := by
    have h := hR F z
    change R F z = regularExhaustionSmoothHeat I g t ht F
      ((extChartAt I x).symm (e.symm (e (extChartAt I x x)))) at h
    simpa only [e.symm_apply_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)] using h
  rw [← heq]
  exact (norm_boundedHolderSpace_apply_le (R F) z).trans (R.le_opNorm F)

def regularExhaustionHeatPointEvaluation (t : ℝ) (ht : 0 < t) (x : M) : L2 →L[ℝ] ℝ := by
  let L : L2 →ₗ[ℝ] ℝ :=
    { toFun := fun F => regularExhaustionSmoothHeat I g t ht F x
      map_add' := fun F G => congrArg (fun f : C^∞⟮I, M; ℝ⟯ => f x)
        ((regularExhaustionSmoothHeatLinear I g t ht).map_add F G)
      map_smul' := fun c F => congrArg (fun f : C^∞⟮I, M; ℝ⟯ => f x)
        ((regularExhaustionSmoothHeatLinear I g t ht).map_smul c F) }
  exact L.mkContinuous (regularExhaustionHeatPointEvaluation_bound I g t ht x).choose
    (regularExhaustionHeatPointEvaluation_bound I g t ht x).choose_spec.2

def regularExhaustionHeatRow (t : ℝ) (ht : 0 < t) (x : M) : L2 :=
  (InnerProductSpace.toDual ℝ L2).symm (regularExhaustionHeatPointEvaluation I g t ht x)

theorem regularExhaustionHeatRow_inner (t : ℝ) (ht : 0 < t) (x : M) (F : L2) :
    inner ℝ (regularExhaustionHeatRow I g t ht x) F = regularExhaustionSmoothHeat I g t ht F x :=
  InnerProductSpace.toDual_symm_apply

theorem regularExhaustionHeatRow_chart_continuous (a : M) {Ω W : Set V}
    (hΩ : IsOpen Ω) (hWT : closure W ⊆ Ω)
    (hΩT : Ω ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hW : IsOpen W) (hWc : IsCompact (closure W)) (hWv : Convex ℝ W)
    (t : ℝ) (ht : 0 < t) :
    Continuous (fun z : W => regularExhaustionHeatRow I g t ht
      ((extChartAt I a).symm ((toEuclidean (E := MorseModel (m + 1))).symm z))) := by
  obtain ⟨R, hR⟩ := regularExhaustionHeat_holderLift I g a hΩ hWT hΩT hW hWc hWv t ht
  obtain ⟨k, hk, hrep, _⟩ := exists_lipschitz_riesz_of_boundedHolder R
  have heq : k = fun z : W => regularExhaustionHeatRow I g t ht
      ((extChartAt I a).symm ((toEuclidean (E := MorseModel (m + 1))).symm z)) := by
    funext z
    apply ext_inner_right ℝ
    intro F
    rw [hrep, regularExhaustionHeatRow_inner]
    exact hR F z
  rw [← heq]
  exact hk.continuous

theorem regularExhaustionHeatRow_continuous (t : ℝ) (ht : 0 < t) :
    Continuous (regularExhaustionHeatRow I g t ht) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := toEuclidean (E := MorseModel (m + 1))
  let y := e (extChartAt I x x)
  obtain ⟨r, hr, hrT⟩ := chart_ball I x
  let W := Metric.ball y r
  have hWc : IsCompact (closure W) := by
    rw [closure_ball y hr.ne']
    exact isCompact_closedBall _ _
  have hk := regularExhaustionHeatRow_chart_continuous I g x
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen x) hrT (subset_refl _)
    Metric.isOpen_ball hWc (convex_ball y r) t ht
  let U := (chartAt H x).source ∩ (fun z => e (extChartAt I x z)) ⁻¹' W
  have hc : ContinuousOn (fun z => e (extChartAt I x z)) (chartAt H x).source :=
    e.continuous.comp_continuousOn (by
      simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) x)
  have hU : IsOpen U := hc.isOpen_inter_preimage (chartAt H x).open_source Metric.isOpen_ball
  have hxU : x ∈ U := ⟨mem_chart_source H x, Metric.mem_ball_self hr⟩
  let j : U → W := fun z => ⟨e (extChartAt I x z), z.property.2⟩
  have hj : Continuous j := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp (hc.mono inter_subset_left)
  have heq : (fun z : W => regularExhaustionHeatRow I g t ht
      ((extChartAt I x).symm (e.symm z))) ∘ j =
        fun z : U => regularExhaustionHeatRow I g t ht z := by
    funext z
    change regularExhaustionHeatRow I g t ht ((extChartAt I x).symm
      (e.symm (e (extChartAt I x z)))) = regularExhaustionHeatRow I g t ht z
    rw [e.symm_apply_apply, (extChartAt I x).left_inv (by
      simpa only [extChartAt_source] using z.property.1)]
  have hcont : ContinuousOn (regularExhaustionHeatRow I g t ht) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun z : U => regularExhaustionHeatRow I g t ht z)
    rw [← heq]
    exact hk.comp hj
  exact hcont.continuousAt (hU.mem_nhds hxU)
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

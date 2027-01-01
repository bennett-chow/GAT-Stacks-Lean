/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.HolderParameterEvaluation
import RicciFlow.Analysis.Parabolic.RegularExhaustionLocalizedHolderLift
import RicciFlow.Analysis.Parabolic.RegularExhaustionTimeSmoothing
import RicciFlow.Analysis.Parabolic.RegularExhaustionPointwiseEquation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Joint positive-time and spatial smoothness of actual heat values

Factorization through a fixed positive time, localized Holder lifts, and smooth L2
orbits give joint smoothness in charts. Transport through the manifold charts yields
the intrinsic space-time statement for the same canonical representative.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology BoundedContinuousFunction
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

theorem regularExhaustionHeatFunction_chart_joint_smooth (a : M) (F : L2) :
    ContDiffOn ℝ ∞ (fun q : ℝ × V => regularExhaustionHeatFunction I g q.1 F
      ((extChartAt I a).symm ((toEuclidean (E := MorseModel (m + 1))).symm q.2)))
      (Ioi 0 ×ˢ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a) := by
  let S := regularExhaustionHeatSemigroup I g
  let ψ : V → M := fun z => (extChartAt I a).symm
    ((toEuclidean (E := MorseModel (m + 1))).symm z)
  apply contDiffOn_infty.mpr
  intro k q hq
  obtain ⟨t, z⟩ := q
  obtain ⟨ht, hz⟩ := hq
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen a) z hz
  let W := Metric.ball z (r / 2)
  have hW : IsOpen W := Metric.isOpen_ball
  have hWc : IsCompact (closure W) := by
    rw [closure_ball z (by positivity : (0 : ℝ) < r / 2).ne']
    exact isCompact_closedBall _ _
  have hWT : closure W ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a := by
    rw [closure_ball z (by positivity : (0 : ℝ) < r / 2).ne']
    exact (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hrT
  let η : ContDiffBump z := ⟨r / 8, r / 4, by positivity, by linarith⟩
  have hηW : tsupport (η : V → ℝ) ⊆ W := by
    rw [η.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [η]; linarith : η.rOut < r / 2)
  let b := t / 2
  have hb : 0 < b := half_pos ht
  have hbt : b < t := half_lt_self ht
  obtain ⟨R, hR⟩ := regularExhaustionHeat_localizedHolderLift I g k a hW hWc
    (convex_ball _ _) hWT η η.contDiff η.hasCompactSupport hηW b hb
  let p : ℝ → ContDiffHolderSpace («V» := V) (F := ℝ) k 1 := fun s => R (S s F)
  have hp : ContDiffOn ℝ ∞ p (Ioi 0) :=
    R.contDiff.comp_contDiffOn (regularExhaustionHeat_time_smooth I g F)
  have heval := contDiff_holder_parameter k 1 isOpen_Ioi p hp
  have hshift : ContDiffAt ℝ k (fun q : ℝ × V => (q.1 - b, q.2)) (t, z) :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd
  have hpoint : (t - b, z) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set V) :=
    ⟨sub_pos.mpr hbt, mem_univ z⟩
  have hlocal :=
    (heval.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hpoint)).comp (t, z) hshift
  have heq : (fun q : ℝ × V => regularExhaustionHeatFunction I g q.1 F (ψ q.2)) =ᶠ[𝓝 (t, z)]
      (fun q : ℝ × V => p (q.1 - b) q.2) := by
    have hηnear : ∀ᶠ q : ℝ × V in 𝓝 (t, z), η q.2 = 1 :=
      η.eventuallyEq_one.comp_tendsto continuous_snd.continuousAt
    have htnear : ∀ᶠ q : ℝ × V in 𝓝 (t, z), b < q.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds hbt)
    filter_upwards [hηnear, htnear] with q hηq htq
    change regularExhaustionHeatFunction I g q.1 F (ψ q.2) = R (S (q.1 - b) F) q.2
    rw [hR, hηq, one_mul, regularExhaustionHeatFunction_pos I g q.1 (hb.trans htq)]
    have hs := regularExhaustionSmoothHeat_add I g b (q.1 - b) hb (sub_pos.mpr htq) F
    have hs' := congrArg (fun v : C^∞⟮I, M; ℝ⟯ => v (ψ q.2)) hs
    simpa only [add_sub_cancel] using hs'
  exact (hlocal.congr_of_eventuallyEq heq).contDiffWithinAt
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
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

theorem regularExhaustionHeatFunction_joint_smooth (F : L2) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => regularExhaustionHeatFunction I g q.1 F q.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨t, x⟩ ht
  let e := toEuclidean (E := MorseModel (m + 1))
  have hz : e (extChartAt I x x) ∈
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) x :=
    ⟨extChartAt I x x, (extChartAt I x).map_source (mem_extChartAt_source x), rfl⟩
  have hpoint : (t, e (extChartAt I x x)) ∈
      Ioi (0 : ℝ) ×ˢ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) x :=
    ⟨ht.1, hz⟩
  have hs := (regularExhaustionHeatFunction_chart_joint_smooth I g x F).contDiffAt
    ((isOpen_Ioi.prod
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen x)).mem_nhds hpoint)
  have he : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => e (extChartAt I x y)) x :=
    e.contDiff.contMDiff.contMDiffAt.comp x contMDiffAt_extChartAt
  have hcoord : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × V) ∞
      (fun q : ℝ × M => (q.1, e (extChartAt I x q.2))) (t, x) := by
    have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd : ℝ × M → M) (t, x) :=
      contMDiffAt_snd
    have hc := he.comp (t, x) hsnd
    exact contMDiffAt_fst.prodMk_space hc
  have hlocal := hs.contMDiffAt.comp (t, x) hcoord
  have heq : (fun q : ℝ × M => regularExhaustionHeatFunction I g q.1 F q.2) =ᶠ[𝓝 (t, x)]
      (fun q : ℝ × M => regularExhaustionHeatFunction I g q.1 F
        ((extChartAt I x).symm (e.symm (e (extChartAt I x q.2))))) := by
    have hnear : ∀ᶠ q : ℝ × M in 𝓝 (t, x), q.2 ∈ (chartAt H x).source :=
      continuous_snd.continuousAt.eventually
        ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
    filter_upwards [hnear] with q hq
    rw [e.symm_apply_apply, (extChartAt I x).left_inv (by simpa only [extChartAt_source] using hq)]
  exact (hlocal.congr_of_eventuallyEq heq).contMDiffWithinAt
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.OneSubInverseDomainPowers
import RicciFlow.Analysis.Elliptic.WeakPoissonInteriorSobolev
import RicciFlow.Analysis.Elliptic.RegularExhaustionLocalRegularity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Iterated
import DifferentialGeometry.Analysis.Integration.Measure.ContinuousRepresentative

/-!
# Smooth representatives on the common domain of all resolvent powers

Iterated local elliptic regularity gives every Sobolev order for the intersection
of the ranges of the canonical resolvent powers. Sobolev embedding and compatible
local representatives produce one unique global smooth representative of its
actual L² class.
-/
noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.EuclideanIteratedEmbedding
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ (MorseModel (m + 1))))

private theorem regularExhaustionGenerator_memWkp_even (k : ℕ) (a : M) {Ω W : Set V}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hW : IsOpen W) (hWΩ : closure W ⊆ Ω) (u : L2)
    (hu : ∀ j : ℕ, u ∈ (regularExhaustionResolvent I g 1 zero_lt_one ^ j).range) :
    MemWkp (2 * k) 2 (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I a u) W := by
  let : NeZero (Module.finrank ℝ (MorseModel (m + 1))) := ⟨by simp [MorseModel]⟩
  induction k generalizing Ω W u with
  | zero =>
    exact memLp_chartPushedRaw_of_local_compact g a hW.measurableSet
      (hΩc.of_isClosed_subset isClosed_closure (hWΩ.trans subset_closure))
      (hWΩ.trans subset_closure |>.trans hΩT) (Lp.memLp u)
  | succ k ih =>
    have hWc := hΩc.of_isClosed_subset isClosed_closure (hWΩ.trans subset_closure)
    obtain ⟨Z, hZ, hWZ, hZΩ⟩ := hWc.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hWΩ)
    have hZc := hΩc.of_isClosed_subset isClosed_closure (hZΩ.trans subset_closure)
    let R := regularExhaustionResolvent I g 1 zero_lt_one
    have hud : u ∈ (regularExhaustionGenerator I g).domain := by
      change u ∈ R.range
      simpa only [pow_one] using hu 1
    let uD : (regularExhaustionGenerator I g).domain := ⟨u, hud⟩
    let v := regularExhaustionGenerator I g uD
    have hv : ∀ j : ℕ, v ∈ (R ^ j).range :=
      ContinuousLinearMap.oneSubInverse_mem_all_power_ranges R
        (regularExhaustionResolvent_injective I g 1 zero_lt_one) uD hu
    have hvreg := ih hΩ hΩc hΩT hZ hZΩ v hv
    obtain ⟨G, hG, hGn, hweak⟩ := regularExhaustionGenerator_weakGradient I g uD
    have hforce (φ : compactlySupportedSmoothFunctions I M) :
        (∫ x, g.inner x (G x) (gradFun g φ.val x) ∂riemannianVolumeMeasure I M g) =
          ∫ x, (-v x) * φ.val x ∂riemannianVolumeMeasure I M g := by
      rw [hweak]
      simp only [neg_mul, integral_neg]
      rfl
    have hneg : DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I a
        (fun x => -v x) = fun z =>
          -DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I a v z := by
      funext z
      unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
      split_ifs <;> simp
    have hfreg : MemWkp (2 * k) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I a (fun x => -v x)) Z := by
      rw [hneg]
      exact MemWkp.neg (by norm_num : (1 : ℝ≥0∞) ≤ 2) hZ hvreg
    have hreg := hG.memWkp_chart_poisson (Lp.memLp u) hGn (Lp.memLp v).neg
      hforce a hZ hZc (hZΩ.trans subset_closure |>.trans hΩT) hW hWZ (2 * k) hfreg
    convert hreg using 1

theorem regularExhaustionGenerator_memWkp_all (k : ℕ) (a : M) {Ω W : Set V}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hW : IsOpen W) (hWΩ : closure W ⊆ Ω) (u : L2)
    (hu : ∀ j : ℕ, u ∈ (regularExhaustionResolvent I g 1 zero_lt_one ^ j).range) :
    MemWkp k 2 (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I a u) W :=
  MemWkp.le_of_le (by omega : k ≤ 2 * k)
    (regularExhaustionGenerator_memWkp_even I g k a hΩ hΩc hΩT hW hWΩ u hu)

theorem regularExhaustionGenerator_smooth_chart (a : M) {Ω W : Set V}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hW : IsOpen W) (hWΩ : closure W ⊆ Ω) (u : L2)
    (hu : ∀ j : ℕ, u ∈ (regularExhaustionResolvent I g 1 zero_lt_one ^ j).range) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v W ∧
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I a u =ᵐ[volume.restrict W] v := by
  let : NeZero (Module.finrank ℝ (MorseModel (m + 1))) := ⟨by simp [MorseModel]⟩
  apply exists_contDiffOn_ae_eq_of_forall_memWkp_two hW
  intro k
  exact regularExhaustionGenerator_memWkp_all I g k a hΩ hΩc hΩT hW hWΩ u hu
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.EuclideanIteratedEmbedding
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ (MorseModel (m + 1))))

private theorem regularExhaustionGenerator_local_smooth_all_ranges (u : L2)
    (hu : ∀ j : ℕ, u ∈ (regularExhaustionResolvent I g 1 zero_lt_one ^ j).range) (x : M) :
    ∃ (U : Set M) (w : M → ℝ), IsOpen U ∧ x ∈ U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w U ∧
      w =ᵐ[(riemannianVolumeMeasure I M g).restrict U] u := by
  let e := toEuclidean (E := MorseModel (m + 1))
  let y := e (extChartAt I x x)
  have hyT : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) x :=
    ⟨extChartAt I x x, (extChartAt I x).map_source (mem_extChartAt_source x), rfl⟩
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen x) y hyT
  let Ω := Metric.ball y (r / 2)
  let W := Metric.ball y (r / 4)
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hW : IsOpen W := Metric.isOpen_ball
  have hΩc : IsCompact (closure Ω) := by
    rw [closure_ball y (by positivity : (0 : ℝ) < r / 2).ne']
    exact isCompact_closedBall _ _
  have hWc : IsCompact (closure W) := by
    rw [closure_ball y (by positivity : (0 : ℝ) < r / 4).ne']
    exact isCompact_closedBall _ _
  have hΩT : closure Ω ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) x := by
    rw [closure_ball y (by positivity : (0 : ℝ) < r / 2).ne']
    exact (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hrT
  have hWΩ : closure W ⊆ Ω := by
    rw [closure_ball y (by positivity : (0 : ℝ) < r / 4).ne']
    exact Metric.closedBall_subset_ball (by linarith : r / 4 < r / 2)
  have hWT := hWΩ.trans subset_closure |>.trans hΩT
  have hWs := subset_closure.trans hWT
  obtain ⟨v, hv, huv⟩ := regularExhaustionGenerator_smooth_chart I g x hΩ hΩc hΩT hW hWΩ u hu
  let U := (chartAt H x).source ∩ (fun z => e (extChartAt I x z)) ⁻¹' W
  let w : M → ℝ := fun z => v (e (extChartAt I x z))
  have hU : IsOpen U := by
    have hc : ContinuousOn (fun z => e (extChartAt I x z)) (chartAt H x).source :=
      e.continuous.comp_continuousOn (by
        simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) x)
    exact hc.isOpen_inter_preimage (chartAt H x).open_source hW
  have hxU : x ∈ U := ⟨mem_chart_source H x, Metric.mem_ball_self (by positivity)⟩
  have hw : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w U := by
    intro z hz
    have hvz := (hv.contDiffAt (hW.mem_nhds hz.2)).contMDiffAt
    have he : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, V) ∞ e (extChartAt I x z) :=
      e.contDiff.contMDiff.contMDiffAt
    exact (hvz.comp z (he.comp z (contMDiffAt_extChartAt' hz.1))).contMDiffWithinAt
  have hwu : w =ᵐ[(riemannianVolumeMeasure I M g).restrict U] u := by
    have ha := ae_chart_of_ae_local_compact g x hW hWc hWT huv
    filter_upwards [ha, ae_restrict_mem hU.measurableSet] with z hz hzU
    rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem x u (hWs hzU.2),
      e.symm_apply_apply, (extChartAt I x).left_inv (by
        simpa only [extChartAt_source] using hzU.1)] at hz
    exact hz.symm
  exact ⟨U, w, hU, hxU, hw, hwu⟩

theorem regularExhaustionGenerator_unique_smooth_representative (u : L2)
    (hu : ∀ j : ℕ, u ∈ (regularExhaustionResolvent I g 1 zero_lt_one ^ j).range) :
    ∃! v : C^∞⟮I, M; ℝ⟯, (v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] u := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨v, hvc, hvu⟩ := exists_continuousOn_ae_eq_of_locally_continuousOn_ae_eq μ
    (Ω := univ) (w := (u : M → ℝ)) (fun x _ => by
      obtain ⟨U, w, hU, hxU, hw, hwu⟩ :=
        regularExhaustionGenerator_local_smooth_all_ranges I g u hu x
      exact ⟨U, w, hU, hxU, subset_univ _, hw.continuousOn, hwu⟩)
  have hvs : ContMDiff I 𝓘(ℝ, ℝ) ∞ v := by
    apply contMDiffOn_univ.mp
    apply contMDiffOn_of_locally_contMDiffOn
    intro x _
    obtain ⟨U, w, hU, hxU, hw, hwu⟩ :=
        regularExhaustionGenerator_local_smooth_all_ranges I g u hu x
    have hvuU : v =ᵐ[μ.restrict U] u := ae_restrict_of_ae_restrict_of_subset (subset_univ _) hvu
    have heq : EqOn v w U := μ.eqOn_open_of_ae_eq (hvuU.trans hwu.symm) hU
      (hvc.mono (subset_univ _)) hw.continuousOn
    exact ⟨U, hU, hxU, (hw.mono inter_subset_right).congr (fun y hy => heq hy.2)⟩
  have ha : v =ᵐ[μ] u := by simpa only [Measure.restrict_univ] using hvu
  refine ⟨⟨v, hvs⟩, ha, ?_⟩
  intro w hw
  apply DFunLike.ext
  intro x
  exact congrFun (Measure.eq_of_ae_eq (hw.trans ha.symm) w.contMDiff.continuous hvs.continuous) x
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

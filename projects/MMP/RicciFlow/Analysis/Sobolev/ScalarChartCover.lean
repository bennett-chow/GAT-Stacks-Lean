/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Coordinates.CountableCover
import RicciFlow.Analysis.Sobolev.ScalarChartMetricVolume
import RicciFlow.Analysis.Sobolev.ScalarChartPartial

/-!
# A controlled countable family for native scalar H¹ elements

The selected geometric patches carry the actual coordinate partial maps and physical
metric-energy interfaces, with constants chosen before all completion data.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff ENNReal Matrix

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Eucl" => EuclideanSpace ℝ Idx

private lemma patch_energy (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
  let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let z := fun x : M => toEuclidean (extChartAt I α x)
  let D := scalarChartPartial g α hO hOc hOs
  let F := fun (a : TensorH1Compl g 0 0) x =>
    chartMetricVector g α x (fun i => D i a (z x))
  ∃ jMax c : ℝ, 0 < jMax ∧ 0 < c ∧
    (∀ y ∈ closure O, 0 < chartDensity g α (κ y) ∧
      chartDensity g α (κ y) ≤ jMax) ∧
    (∀ y ∈ closure O, ∀ ξ : Idx → ℝ,
      c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (chartGramMatrix g α (κ y) *ᵥ ξ)) ∧
    ∀ a b : TensorH1Compl g 0 0,
      Integrable (fun x => g.inner x (F a x) (F b x))
        ((riemannianVolumeMeasure I M g).restrict (W)) ∧
      Integrable (fun y => ((fun i => D i a y) ⬝ᵥ
        (chartInvGramMatrix g α (κ y) *ᵥ (fun i => D i b y))) *
          chartDensity g α (κ y)) (volume.restrict O) ∧
      (∫ x in W, g.inner x (F a x) (F b x) ∂riemannianVolumeMeasure I M g) =
        ∫ y in O, ((fun i => D i a y) ⬝ᵥ
          (chartInvGramMatrix g α (κ y) *ᵥ (fun i => D i b y))) *
            chartDensity g α (κ y) ∧
      Integrable (fun x => g.inner x (F a x) (F a x))
        ((riemannianVolumeMeasure I M g).restrict (W)) ∧
      (∫ x in W, g.inner x (F a x) (F a x) ∂riemannianVolumeMeasure I M g) ≤
        (jMax / c) * ∑ i, ‖D i a‖ ^ 2 ∧
      Integrable (fun x => g.inner x (F a x - F b x) (F a x - F b x))
        ((riemannianVolumeMeasure I M g).restrict (W)) ∧
      (∫ x in W, g.inner x (F a x - F b x) (F a x - F b x)
        ∂riemannianVolumeMeasure I M g) ≤ (jMax / c) * ∑ i, ‖D i a - D i b‖ ^ 2 := by
  obtain ⟨_, _, j, c, hj, hc, hJ, hA, hb⟩ :=
    exists_chartMetricVector_riemannianVolume_bounds g α hO hOc hOs
  refine ⟨j, c, hj, hc, hJ, hA, ?_⟩
  intro a b
  obtain ⟨_, _, _, hi, hq, heq, hdiag, hbound, hdiff, _, hdb, _⟩ :=
    hb (fun i => scalarChartPartial g α hO hOc hOs i a)
      (fun i => scalarChartPartial g α hO hOc hOs i b)
  exact ⟨hi, hq, heq, hdiag, hbound, hdiff, hdb⟩

/-- A countable controlled chart cover carries the canonical native partials and finite
physical metric pairings; each patch's constants are chosen before all scalar H¹ data. -/
theorem exists_countable_scalarChart_energy_cover (g : SmoothRiemannianMetric I M) :
  let O := fun (α : M) (r : ℝ) => Metric.ball (toEuclidean (extChartAt I α α)) r
  let W := fun (α : M) (r : ℝ) =>
    (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O α r
  ∃ S : Set (M × ℝ), S.Countable ∧ (⋃ p ∈ S, W p.1 p.2) = univ ∧
    ∀ p ∈ S, 0 < p.2 ∧
      ∃ (hO : IsOpen (O p.1 p.2)) (hOc : IsCompact (closure (O p.1 p.2)))
        (hOs : closure (O p.1 p.2) ⊆ Chart.chartTargetEuclid (I := I) p.1),
      IsOpen (W p.1 p.2) ∧ p.1 ∈ W p.1 p.2 ∧ IsCompact (closure (W p.1 p.2)) ∧
      closure (W p.1 p.2) ⊆ (chartAt H p.1).source ∧
      let κ := fun y : Eucl => (extChartAt I p.1).symm ((toEuclidean (E := E)).symm y)
      let z := fun x : M => toEuclidean (extChartAt I p.1 x)
      let D := scalarChartPartial g p.1 hO hOc hOs
      let F := fun (a : TensorH1Compl g 0 0) x =>
        chartMetricVector g p.1 x (fun i => D i a (z x))
      ∃ jMax c : ℝ, 0 < jMax ∧ 0 < c ∧
        (∀ y ∈ closure (O p.1 p.2), 0 < chartDensity g p.1 (κ y) ∧
          chartDensity g p.1 (κ y) ≤ jMax) ∧
        (∀ y ∈ closure (O p.1 p.2), ∀ ξ : Idx → ℝ,
          c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (chartGramMatrix g p.1 (κ y) *ᵥ ξ)) ∧
        ∀ a b : TensorH1Compl g 0 0,
          Integrable (fun x => g.inner x (F a x) (F b x))
            ((riemannianVolumeMeasure I M g).restrict (W p.1 p.2)) ∧
          Integrable (fun y => ((fun i => D i a y) ⬝ᵥ
            (chartInvGramMatrix g p.1 (κ y) *ᵥ (fun i => D i b y))) *
              chartDensity g p.1 (κ y)) (volume.restrict (O p.1 p.2)) ∧
          (∫ x in W p.1 p.2, g.inner x (F a x) (F b x) ∂riemannianVolumeMeasure I M g) =
            ∫ y in O p.1 p.2, ((fun i => D i a y) ⬝ᵥ
              (chartInvGramMatrix g p.1 (κ y) *ᵥ (fun i => D i b y))) *
                chartDensity g p.1 (κ y) ∧
          Integrable (fun x => g.inner x (F a x) (F a x))
            ((riemannianVolumeMeasure I M g).restrict (W p.1 p.2)) ∧
          (∫ x in W p.1 p.2, g.inner x (F a x) (F a x) ∂riemannianVolumeMeasure I M g) ≤
            (jMax / c) * ∑ i, ‖D i a‖ ^ 2 ∧
          Integrable (fun x => g.inner x (F a x - F b x) (F a x - F b x))
            ((riemannianVolumeMeasure I M g).restrict (W p.1 p.2)) ∧
          (∫ x in W p.1 p.2, g.inner x (F a x - F b x) (F a x - F b x)
            ∂riemannianVolumeMeasure I M g) ≤ (jMax / c) * ∑ i, ‖D i a - D i b‖ ^ 2 := by
  obtain ⟨S, hS, hcover, hpatch⟩ := exists_countable_chartBall_cover (I := I) (M := M)
  refine ⟨S, hS, hcover, ?_⟩
  intro p hp
  obtain ⟨hr, hO, hOc, hOs, hW, hcenter, hWc, hWs⟩ := hpatch p hp
  refine ⟨hr, hO, hOc, hOs, hW, hcenter, hWc, hWs, ?_⟩
  exact patch_energy g p.1 hO hOc hOs

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

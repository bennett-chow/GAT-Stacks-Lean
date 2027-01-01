/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformCentreExamples
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClausesExamples

/-!
# Examples for the export of Lemma 9.23 to Theorem 9.21 (lanes UC-G and L7-A)

Consumers of `Lemma923ChartExport` (Bamler 2023, Section 9.4, Lemma 9.23 and the domain clause of
Theorem 9.21; the route-A′ contract, the related development):

- the export `lemma923_chart_uniform_bounded hS hI hIn hcompat` is accepted as the hypothesis
  `hexp` of IC-107's consumers `domain_below_of_export`, `uniformChartAt_of_export` and
  `a1_open_of_export`, with no further hypothesis;
- `pointPair_exists_convergenceChart_stageBoundsOn` (non-vacuity, R-AIR16 A1): for the chart
  realization of UC1 and UC6 of the constant one-point sequence (dimension `0`), every hypothesis
  of `Realization.IsChartRealization.exists_convergenceChart_stageBoundsOn` is discharged, with
  UC-H's `stageBounds_parabolicBall_of_isChartRealization` at dimension `0` (its `ConjugateField`
  from S7(a) inside the member lemma), so the one-point flow has an atlas member with the
  contract's stage bounds on a parabolic neighbourhood of its point;
- `pointPair_uniformBoundedChartAt`: the conclusion of the export, `x_∞ ∈ R^∞` and
  `UniformBoundedChartAt`, holds at the point of the constant one-point sequence (the member above
  serves every subsequence, since the sequence is constant).
- `pointWitness`, `point_isSmoothAt`, `point_export` (R-AIR18 A1, after the reviewer's consumer):
  a concrete witness of Definition 9.20 at the point of the constant one-point sequence (scale
  `1/2`, the clauses from G2's `regularClauses_of_bounds` at the identity chart), and the export
  `lemma923_chart_uniform_bounded` applied to it with every hypothesis discharged.

Labels: P for the consumers, the dimension-0 member and the export at `pointWitness`; `pointWitness`
is a definition (D). No K.
-/

open Set Filter Topology
open DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.ChartExportExamples

open Lemma923Map Lemma923Map.Examples SmoothConvergence.Examples SmoothConvergence.ZeroDimExamples
open ChartFlow

section Consumers

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- **The export has exactly the type of `hexp`** of IC-107's consumers: at every point of `R*`
below a time of `I^∞`, `x_∞ ∈ R^∞` and the bounded uniform chart clause. -/
example (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P) :
    ∀ x : (P none).flow.SpaceTime, IsSmoothAt C J hI hIn hcompat x →
      (∃ s ∈ I none, (x.time : ℝ) < s) →
        x ∈ (P none).flow.regularPart ∧ UniformBoundedChartAt P C J x :=
  lemma923_chart_uniform_bounded hS hI hIn hcompat

/-- **The domain clause of Theorem 9.21 below `sup I^∞`, unconditionally** (Lemma
`domain_below_of_export` of IC-107 fed the export): at a point of `R*` below a time of `I^∞`,
`x_∞ ∈ R^∞` and an open neighbourhood of `x_∞` lies in `R^∞ ∩ R*` and below a time of `I^∞`. -/
example (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (hx : IsSmoothAt C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    xInf ∈ (P none).flow.regularPart ∧
      ∃ U : Set (P none).flow.SpaceTime, IsOpen U ∧ xInf ∈ U ∧
        U ⊆ (P none).flow.regularPart ∧ U ⊆ smoothSet C J hI hIn hcompat ∧
        ∀ z ∈ U, ∃ s ∈ I none, (z.time : ℝ) < s :=
  domain_below_of_export hS hI hIn hcompat (lemma923_chart_uniform_bounded hS hI hIn hcompat)
    xInf hx hlt

/-- **The hypothesis `huni` of the atlas form of Theorem 9.21, unconditionally**
(`uniformChartAt_of_export` fed the export): F0's uniform chart clause at every point of `R*`
below a time of `I^∞`. -/
example (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P) :
    ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      UniformChartAt P C J x :=
  uniformChartAt_of_export hI hIn hcompat (lemma923_chart_uniform_bounded hS hI hIn hcompat)

/-- **`R*` is open and `R* ⊆ R^∞`** when every point of `R*` lies below a time of `I^∞`
(`a1_open_of_export` fed the export). -/
example (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (hlt : ∀ x ∈ smoothSet C J hI hIn hcompat, ∃ s ∈ I none, (x.time : ℝ) < s) :
    IsOpen (smoothSet C J hI hIn hcompat) ∧
      smoothSet C J hI hIn hcompat ⊆ (P none).flow.regularPart :=
  a1_open_of_export hS hI hIn hcompat (lemma923_chart_uniform_bounded hS hI hIn hcompat) hlt

/-- **The local chart form and the bounded clause agree on the point**: the member of
`lemma923_chart` contains `x_∞` in its image. -/
example (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (hx : IsSmoothAt C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ K : ConvergenceChart (fun o => P (o.map ns)) (C.reindex (Option.map ns)) J,
        xInf ∈ range K.lim.toSpaceTime :=
  (lemma923_chart hS hI hIn hcompat xInf hx hlt).imp fun _ ⟨hns, K, hK, _⟩ => ⟨hns, K, hK⟩

end Consumers

/-! ### Dimension `0`: every hypothesis discharged -/

/-- **An atlas member with the contract's stage bounds for the constant one-point sequence**
(non-vacuity of `Realization.IsChartRealization.exists_convergenceChart_stageBoundsOn` and of UC-H
in dimension `0`, R-AIR16 A1). For the chart realization `D` of UC1 and UC6 of the constant
one-point sequence with the identity charts `onePointChart` (base bounds `pointFlow_bounds`,
uniform shape `(1/12, ρu, A')`, `MassPos` by `massPos_of_dim_eq_zero`) and the scales `ρ`, `ρ_W`
of `exists_uniform_stageScales`: `P^*(x_∞; ρ_W)` is a neighbourhood of the point, the point is
regular, and some atlas member along a subsequence has `P^*(x_∞; ρ_W)` in its image and the stage
bounds at scale `ρ` on it. The clauses are UC7 (`parabolicBall_subset_range_of_uniformShape`),
`D.below_top` and `stageBounds_parabolicBall_of_isChartRealization` at dimension `0`, whose
`HeatField` (L6b) and `ConjugateField` (S7(a)) are supplied by the member lemma. -/
theorem pointPair_exists_convergenceChart_stageBoundsOn :
    ∃ ρW : ℝ≥0, 0 < ρW ∧ ∃ hbW : (basePoint.time : ℝ) - ((ρW ^ 2 : ℝ≥0) : ℝ) ∈ pointPair.times,
      pointPair.flow.parabolicBall basePoint ρW hbW ∈ 𝓝 basePoint ∧ ∃ ρ : ℝ, 0 < ρ ∧
        basePoint ∈ pointPair.flow.regularPart ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
          ∃ K : ConvergenceChart (fun _ : Option ℕ => pointPair)
              (pointCorrespondence.reindex (Option.map ns)) univ,
            pointPair.flow.parabolicBall basePoint ρW hbW ⊆ range K.lim.toSpaceTime ∧
              (∀ z ∈ range K.lim.toSpaceTime, ∃ s ∈ (univ : Set ℝ), (z.time : ℝ) < s) ∧
                K.StageBoundsOn (pointPair.flow.parabolicBall basePoint ρW hbW) ρ := by
  obtain ⟨L, D, hC, hlo, hhi, -, -, hA, hρu, -, -, hU, -⟩ :=
    exists_chartRealization_of_chartFlows_uniformShape pointPair_setting basePoint_converges
      (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ)) (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num) one_pos volume_zero_pos (φ₀ := id) strictMono_id
      (fun _ => onePointChart) (fun _ => rfl) (fun _ => (0 : EuclideanSpace ℝ (Fin 0)))
      (fun _ => mem_univ _) (fun _ => rfl) (fun _ => pointFlow_bounds)
      (fun _ _ _ => ⟨mem_univ _, univ_mem⟩)
  have h0 : (basePoint.time : ℝ) = 0 := rfl
  have hm : windowMargin (-1) (basePoint.time : ℝ) 1 (1 ^ 2 / 3) = 1 / 12 := by
    rw [h0]
    norm_num [windowMargin]
  rw [hm] at hlo hhi
  have hsh : D.UniformShape (1 / 12) (uniformLimitBallRadius 0 1)
      (4 * (1 ^ 2 / 3) / uniformRoomRadius 0 1 ^ 2) := ⟨hlo, hhi, hA, hρu, hU⟩
  obtain ⟨ρ, hρ, hsb, ρW₀, hρW₀, hcond⟩ :=
    exists_uniform_stageScales.{0} (A' := 4 * (1 ^ 2 / 3) / uniformRoomRadius 0 1 ^ 2) 0 0
      one_pos volume_zero_pos (show (0 : ℝ) < 1 / 12 by norm_num)
      (uniformLimitBallRadius_pos (n := 0) one_pos)
  obtain ⟨α', hα', hshift⟩ := hsb 0 le_rfl
  obtain ⟨h1, h2, h3, h4⟩ := hcond ρW₀ hρW₀ le_rfl 0 le_rfl
  have hρW : (0 : ℝ≥0) < ⟨ρW₀, hρW₀.le⟩ := hρW₀
  have hbW : (basePoint.time : ℝ) - (((⟨ρW₀, hρW₀.le⟩ : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ∈ pointPair.times :=
    mem_univ _
  refine ⟨⟨ρW₀, hρW₀.le⟩, hρW, hbW, pointPair.flow.parabolicBall_mem_nhds basePoint _ hρW hbW, ρ,
    hρ, hC.exists_convergenceChart_stageBoundsOn (fun _ => pointFlow_bounds)
      (fun _ _ _ => ⟨mem_univ _, univ_mem⟩) (D.massPos_of_dim_eq_zero fun k => hC.dim_eq k)
      fun Φ Cs X hheat hconj => ⟨(X.parabolicBall_subset_range_of_uniformShape hsh hρW h1
        hbW).trans (X.range_toSpaceTime_toRegularChart hheat hconj).ge, ?_,
      KernelExtension.stageBounds_parabolicBall_of_isChartRealization hC X hheat hconj
        (fun _ => pointFlow_bounds) hsh hα' hshift hρW h1 h2 h3 h4 hbW⟩⟩
  rintro _ ⟨⟨q, t⟩, rfl⟩
  obtain ⟨s', hs', hhi'⟩ := D.below_top
  exact ⟨s', hs', t.2.2.trans hhi'⟩

/-- **The conclusion of the export holds at the point of the constant one-point sequence**:
`x_∞ ∈ R^∞` and the bounded uniform chart clause `UniformBoundedChartAt`, with
`W = P^*(x_∞; ρ_W)` and the scale `ρ` of `pointPair_exists_convergenceChart_stageBoundsOn`. The
sequence is constant, so the member found there serves every subsequence `σ` (the reindexed data
are those of the constant sequence, definitionally). -/
theorem pointPair_uniformBoundedChartAt :
    basePoint ∈ pointPair.flow.regularPart ∧
      UniformBoundedChartAt (fun _ : Option ℕ => pointPair) pointCorrespondence univ basePoint := by
  obtain ⟨ρW, hρW, hbW, hW, ρ, hρ, hR, ns, hns, K, hWK, hbelow, hst⟩ :=
    pointPair_exists_convergenceChart_stageBoundsOn
  exact ⟨hR, _, hW, ρ, hρ, fun _ _ => ⟨ns, hns, K, hWK, hbelow, hst⟩⟩

/-! ### The export applied to a concrete witness (R-AIR18 A1) -/

section PointWitness

open DifferentialGeometry.Integral.Measure MeasureTheory

/-- `ℝ⁰`. -/
local notation "ℝ⁰" => EuclideanSpace ℝ (Fin 0)

/-- **A witness of Definition 9.20** at the point of the constant one-point sequence, scale
`1/2`, points `x_i = x_∞`: regular, unscathed, curvature and volume from G2's
`regularClauses_of_bounds` at the identity chart `onePointChart` (bounds `pointFlow_bounds`),
convergence `basePoint_converges`, no greatest time (R-AIR18's consumer, verbatim). -/
def pointWitness : Witness (P := fun _ : Option ℕ => pointPair) pointCorrespondence univ
    (fun _ => ordConnected_univ) (fun _ => nontrivial_univ)
    pointPair_setting.regularPartsCompatible' basePoint :=
  have hcl : ∀ n : ℕ, basePoint ∈ pointPair.flow.regularPart ∧
      RegularUnscathed (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
        (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' (some n)
        basePoint (1 / 2) ∧
      RegularCurvatureBound (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
        (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' (some n)
        basePoint (1 / 2) ∧
      ENNReal.ofReal ((riemannianVolumeMeasure (𝓡 0) ℝ⁰ euclideanMetric) univ).toReal ≤
        regularBallVolume (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
          (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' (some n)
          basePoint (1 / 2) := fun n =>
    regularClauses_of_bounds (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
      (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' (o := some n)
      onePointChart (0 : ℝ⁰) (mem_univ 0) one_pos pointFlow_bounds
      fun _ _ => ⟨mem_univ _, univ_mem⟩
  { scale := 1 / 2
    scale_pos := by norm_num
    point := fun _ => basePoint
    converges := basePoint_converges
    regular := Eventually.of_forall fun n => (hcl n).1
    unscathed := Eventually.of_forall fun n => (hcl n).2.1
    curvature := Eventually.of_forall fun n => (hcl n).2.2.1
    volume := lt_of_lt_of_le RegularClausesExamples.volume_zero_ofReal_pos
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n => (hcl n).2.2.2))
    terminal := fun h =>
      ((by linarith [h.2 (mem_univ ((basePoint.time : ℝ) + 1))]) : False).elim }

/-- The convergence is smooth at the point of the constant one-point sequence (`x_∞ ∈ R*`). -/
theorem point_isSmoothAt : IsSmoothAt (P := fun _ : Option ℕ => pointPair) pointCorrespondence
    univ (fun _ => ordConnected_univ) (fun _ => nontrivial_univ)
    pointPair_setting.regularPartsCompatible' basePoint :=
  ⟨pointWitness⟩

/-- **The export applied at a concrete witness**: `lemma923_chart_uniform_bounded` for the
constant one-point sequence, with every hypothesis discharged (`t(x_∞) = 0 < 1 ∈ I^∞ = ℝ`). -/
theorem point_export :
    basePoint ∈ pointPair.flow.regularPart ∧
      UniformBoundedChartAt (fun _ : Option ℕ => pointPair) pointCorrespondence univ basePoint :=
  lemma923_chart_uniform_bounded pointPair_setting (fun _ => ordConnected_univ)
    (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' basePoint
    point_isSmoothAt ⟨1, mem_univ _, by norm_num⟩

end PointWitness

end Bamler.MetricFlow.SmoothConvergence.ChartExportExamples

end

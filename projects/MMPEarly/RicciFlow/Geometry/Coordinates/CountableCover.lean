/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Chart.Defs
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Countable controlled coordinate balls

Sigma compactness extracts a countable cover from positive anchored coordinate balls.
Both coordinate and physical closures are compact and stay in their actual charts.
-/

noncomputable section

open Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Coordinates

open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The Euclidean coordinate ball centered at the actual coordinates of its anchor. -/
def chartBall (I : ModelWithCorners ℝ E H) (α : M) (r : ℝ) : Set Eucl :=
  Metric.ball (toEuclidean (extChartAt I α α)) r

/-- The physical part of an anchored coordinate ball in its actual chart source. -/
def chartBallDomain (I : ModelWithCorners ℝ E H) (α : M) (r : ℝ) : Set M :=
  (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' chartBall I α r

private lemma domain_open (α : M) (r : ℝ) : IsOpen (chartBallDomain I α r) := by
  have hc : ContinuousOn (fun x : M => toEuclidean (extChartAt I α x))
      (chartAt H α).source := by
    simpa only [extChartAt_source, Function.comp_def] using
      (toEuclidean (E := E)).continuous.comp_continuousOn (continuousOn_extChartAt (I := I) α)
  exact hc.isOpen_inter_preimage (chartAt H α).open_source Metric.isOpen_ball

private lemma domain_closure [T2Space M] (α : M) (r : ℝ)
    (hc : IsCompact (closure (chartBall I α r)))
    (hs : closure (chartBall I α r) ⊆ Chart.chartTargetEuclid (I := I) α) :
    IsCompact (closure (chartBallDomain I α r)) ∧
      closure (chartBallDomain I α r) ⊆ (chartAt H α).source := by
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have ht {y : Eucl} (hy : y ∈ closure (chartBall I α r)) :
      (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    obtain ⟨z, hz, rfl⟩ := hs hy
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  have hκ : ContinuousOn κ (closure (chartBall I α r)) :=
    (continuousOn_extChartAt_symm α).comp
      (toEuclidean (E := E)).symm.continuous.continuousOn (fun _ hy => ht hy)
  have hK := hc.image_of_continuousOn hκ
  have hKs : κ '' closure (chartBall I α r) ⊆ (chartAt H α).source := by
    rintro _ ⟨y, hy, rfl⟩
    simpa only [κ, extChartAt_source] using
      (extChartAt I α).map_target (ht hy)
  have hWK : chartBallDomain I α r ⊆ κ '' closure (chartBall I α r) := by
    rintro x ⟨hx, hxr⟩
    refine ⟨toEuclidean (extChartAt I α x), subset_closure hxr, ?_⟩
    simpa only [κ, ContinuousLinearEquiv.symm_apply_apply] using
      (extChartAt I α).left_inv (by simpa only [extChartAt_source] using hx)
  have hcl := closure_minimal hWK hK.isClosed
  exact ⟨hK.of_isClosed_subset isClosed_closure hcl, hcl.trans hKs⟩

private lemma exists_radius [I.Boundaryless] [T2Space M] (α : M) :
    ∃ r : ℝ, 0 < r ∧ IsOpen (chartBall I α r) ∧ IsCompact (closure (chartBall I α r)) ∧
      closure (chartBall I α r) ⊆ Chart.chartTargetEuclid (I := I) α ∧
      IsOpen (chartBallDomain I α r) ∧ α ∈ chartBallDomain I α r ∧
      IsCompact (closure (chartBallDomain I α r)) ∧
      closure (chartBallDomain I α r) ⊆ (chartAt H α).source := by
  have ha : toEuclidean (extChartAt I α α) ∈ Chart.chartTargetEuclid (I := I) α :=
    ⟨extChartAt I α α, (extChartAt I α).map_source (mem_extChartAt_source α), rfl⟩
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((Chart.chartTargetEuclid_isOpen (I := I) α).mem_nhds ha)
  have hc : IsCompact (closure (chartBall I α r)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hs : closure (chartBall I α r) ⊆ Chart.chartTargetEuclid (I := I) α :=
    Metric.closure_ball_subset_closedBall.trans hrs
  exact ⟨r, hr, Metric.isOpen_ball, hc, hs, domain_open α r,
    ⟨mem_chart_source H α, Metric.mem_ball_self hr⟩, domain_closure α r hc hs⟩

/-- A sigma-compact boundaryless manifold has a countable cover by controlled anchored
coordinate balls. The set of anchors/radii is allowed to be empty when the manifold is empty. -/
theorem exists_countable_chartBall_cover [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] :
    ∃ S : Set (M × ℝ), S.Countable ∧ (⋃ p ∈ S, chartBallDomain I p.1 p.2) = univ ∧
      ∀ p ∈ S, 0 < p.2 ∧ IsOpen (chartBall I p.1 p.2) ∧
        IsCompact (closure (chartBall I p.1 p.2)) ∧
        closure (chartBall I p.1 p.2) ⊆ Chart.chartTargetEuclid (I := I) p.1 ∧
        IsOpen (chartBallDomain I p.1 p.2) ∧ p.1 ∈ chartBallDomain I p.1 p.2 ∧
        IsCompact (closure (chartBallDomain I p.1 p.2)) ∧
        closure (chartBallDomain I p.1 p.2) ⊆ (chartAt H p.1).source := by
  classical
  choose r hr using fun α : M => exists_radius (I := I) α
  obtain ⟨A, hA, hcover⟩ := countable_cover_nhds_of_sigmaCompact
    (fun α : M => (hr α).2.2.2.2.1.mem_nhds (hr α).2.2.2.2.2.1)
  refine ⟨(fun α => (α, r α)) '' A, hA.image _, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ α ∈ A, chartBallDomain I α (r α) := by rw [hcover]; trivial
    obtain ⟨α, hα, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨(α, r α), mem_image_of_mem _ hα, hx⟩
  · rintro _ ⟨α, _, rfl⟩
    exact hr α

end DifferentialGeometry.Geometry.Coordinates

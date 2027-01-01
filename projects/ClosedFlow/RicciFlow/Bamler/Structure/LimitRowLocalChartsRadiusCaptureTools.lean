/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLocalChartsRadiusCurvature

/-! # Tools for the capture child of the per-chart curvature-radius floor

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a)): two generic steps of `limitRowLocalChartsRadiusCapture`.

* `exists_uniform_riemannianClosedBallOf`: about the points of a compact set `Q` of a manifold,
  the closed balls of one radius `r > 0` are compact and lie in one compact set `Q'` (finitely
  many compact closed balls `B̄(pᵢ, rᵢ)` whose half-radius balls cover `Q`, and
  `r = minᵢ rᵢ / 2`, by the triangle inequality).
* `LimitRow.windowRegularChart_slice_eq_of_mem`: a window chart of a limit row is static in
  the row manifold along any open interval of its times (it is locally static,
  `LimitRow.eventually_windowRegularChart_slice_eq`, and an interval is preconnected).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Uniform compact closed balls about a compact set -/

section Balls

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]

/-- **Uniform compact closed balls about a compact set.** See the module docstring. -/
theorem exists_uniform_riemannianClosedBallOf (g : SmoothRiemannianMetric I X) {Q : Set X}
    (hQ : IsCompact Q) :
    ∃ r : ℝ, 0 < r ∧ ∃ Q' : Set X, IsCompact Q' ∧ ∀ p ∈ Q,
      IsCompact (riemannianClosedBallOf g p r) ∧ riemannianClosedBallOf g p r ⊆ Q' := by
  classical
  have hr : ∀ p : X, ∃ r : ℝ, 0 < r ∧ IsCompact (riemannianClosedBallOf g p r) := fun p => by
    obtain ⟨r, hr, hc, -⟩ :=
      exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds g p Filter.univ_mem
    exact ⟨r, hr, hc⟩
  choose r hr0 hrc using hr
  obtain ⟨t, -, hcov⟩ := hQ.elim_nhds_subcover (fun p => riemannianClosedBallOf g p (r p / 2))
    (fun p _ => mem_interior_iff_mem_nhds.1
      (mem_interior_riemannianClosedBallOf g p (half_pos (hr0 p))))
  rcases t.eq_empty_or_nonempty with hte | htn
  · refine ⟨1, one_pos, ∅, isCompact_empty, fun p hp => ?_⟩
    have := hcov hp
    simp [hte] at this
  set ρ : ℝ := t.inf' htn (fun p => r p / 2) with hρ
  have hρ0 : 0 < ρ := (Finset.lt_inf'_iff htn).2 fun p _ => half_pos (hr0 p)
  refine ⟨ρ, hρ0, ⋃ p ∈ t, riemannianClosedBallOf g p (r p),
    t.isCompact_biUnion fun p _ => hrc p, fun q hq => ?_⟩
  obtain ⟨p, hpt, hqp⟩ := mem_iUnion₂.1 (hcov hq)
  have hρp : ρ ≤ r p / 2 := Finset.inf'_le _ hpt
  have hsub : riemannianClosedBallOf g q ρ ⊆ riemannianClosedBallOf g p (r p) := by
    intro y hy
    change riemannianEDistOf g p y ≤ ENNReal.ofReal (r p)
    have hqp' : riemannianEDistOf g p q ≤ ENNReal.ofReal (r p / 2) := hqp
    have hy' : riemannianEDistOf g q y ≤ ENNReal.ofReal (r p / 2) :=
      le_trans hy (ENNReal.ofReal_le_ofReal hρp)
    calc riemannianEDistOf g p y ≤ riemannianEDistOf g p q + riemannianEDistOf g q y :=
          riemannianEDistOf_triangle g _ _ _
      _ ≤ ENNReal.ofReal (r p / 2) + ENNReal.ofReal (r p / 2) := add_le_add hqp' hy'
      _ = ENNReal.ofReal (r p) := by
          rw [← ENNReal.ofReal_add (half_pos (hr0 p)).le (half_pos (hr0 p)).le, add_halves]
  exact ⟨(hrc p).of_isClosed_subset (isClosed_riemannianClosedBallOf g q ρ) hsub,
    hsub.trans (subset_biUnion_of_mem (u := fun p => riemannianClosedBallOf g p (r p)) hpt)⟩

end Balls

/-! ## Window charts are static along open intervals of times -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Window charts are static along open intervals of times.** See the module docstring. -/
theorem LimitRow.windowRegularChart_slice_eq_of_mem [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (a : ℝ) (hlt : X.shiftStart < a)
    (c : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
    {H : ℝ≥0} (hH : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.IsHConcentrated H)
    {O : Set ℝ} (hO : IsOpen O) (hOc : O.OrdConnected) (hOs : O ⊆ c.times) (w : c.Carrier)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ O) (h₂ : t₂ ∈ O) :
    (show X.M from (c.slice ⟨t₁, hOs h₁⟩ w).val) =
      (show X.M from (c.slice ⟨t₂, hOs h₂⟩ w).val) := by
  let f : O → X.M := fun t => (show X.M from (c.slice ⟨t, hOs t.2⟩ w).val)
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    have hrow := LimitRow.eventually_windowRegularChart_slice_eq X a hlt c hH (hOs t₀.2)
      (Filter.mem_of_superset (hO.mem_nhds t₀.2) hOs) w
    have hcont : Continuous (fun t : O => (w, (t : ℝ))) :=
      continuous_const.prodMk continuous_subtype_val
    have h := (hcont.tendsto t₀).eventually hrow
    filter_upwards [h] with t ht
    exact ht (hOs t.2)
  have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.1 hOc.isPreconnected
  exact hf.apply_eq_of_preconnectedSpace ⟨t₁, h₁⟩ ⟨t₂, h₂⟩

end RicciFlow.Bamler.Structure

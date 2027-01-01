/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.InteriorSplitStaticCounterexamples
import RicciFlow.Bamler.Structure.RegularOrientedNormalization
import RicciFlow.Bamler.Structure.RegularOrientedCoverRows
import RicciFlow.Bamler.Structure.UnitGeometricRegularity

/-! # Unit regularity with independent source and model universes

The only geometric input is the oriented two-link producer, allowed to act in
the common larger universe. Interior pole reduction and internally oriented
regular cover rows supply its actual normalized bad rows. In particular no
endpoint regularity or normalization producer is an input to this implication.

This does not assert the stronger older normalization record: the necessary
interior pole reduction changes the terminal pole time before scaling.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual unit radius branch with independent source and model universes.
Only the geometric surface producer in the larger universe remains open. -/
theorem unitOneSplitStaticRadiusBound_of_oriented_surface_production_general
    (hdim : Module.finrank ℝ E = 4)
    (hsurface : UnitOneSplitStaticOrientedSurfaceProduction.{max u uE} E) (A : ℝ) :
    UnitOneSplitStaticRadiusBound.{u} E A := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  by_contra hfail
  obtain ⟨X, _, hlim, _, hregular, _⟩ :=
      exists_regular_counterexample_sequence_of_unit_bound_failure hfail
  let Y (i : ℕ) := Classical.choice (exists_oriented_regular_covered_counterexample hdim (X i)
      (hregular i))
  have htol : Tendsto (fun i => (Y i).row.tolerance) atTop (𝓝 0) := by
    have heq : (fun i => (Y i).row.tolerance) = (fun i => (X i).tolerance) :=
      funext (fun i => (Y i).tolerance_eq)
    rw [heq]
    exact hlim
  obtain ⟨Z⟩ := exists_normalized_oriented_counterexamples_on_regular_slabs
    (fun i => (Y i).row) (fun i => (Y i).orientation) (fun i => (Y i).regular_slab) htol
  obtain ⟨ε, hε, hgap⟩ := exists_negative_entropy_gap_of_actual_oneSplitStatic_counterexamples
    hdim Z.rows Z.tolerance_tendsto
  obtain ⟨L⟩ := hsurface Z.budget Z.budget_nonneg Z.rows Z.orientation Z.selfsimilar
    Z.tolerance_tendsto Z.radius_tendsto
  have hW : L.entropy ≤ -ε := le_of_tendsto L.entropy_converges
    ((L.strictMono.tendsto_atTop.eventually hgap).mono fun _ hi => hi.le)
  exact not_negative_entropy_area_of_orientable_unit_link L.surface L.metric
    L.nonempty L.unit_curvature (by linarith only [hW, hε]) L.area

/-- Strict-radius, two-sided actual curvature cylinders on the original source.
The source and model universes remain independent in this public interface. -/
theorem exists_actual_unit_curvature_cylinders_of_oriented_surface_production_general
    (hdim : Module.finrank ℝ E = 4)
    (hsurface : UnitOneSplitStaticOrientedSurfaceProduction.{max u uE} E) (A : ℝ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
      X.kernelStart ≤ splittingStart X.time η 1 → -A ≤ X.entropy →
      X.oneSplit η → X.almostStatic η →
      ∀ ρ ∈ Ioo 0 η, ∀ s ∈ X.domain.carrier,
        s ∈ Icc (X.time - ρ ^ 2) (X.time + ρ ^ 2) →
        ∀ y ∈ riemannianBallOf (X.data.S.base.metric X.time) X.data.basepoint ρ,
          Real.sqrt (Tensor0SBundle.normSq0S (X.data.S.base.metric s) y 4
            (metricRm04At (X.data.S.base.metric s) y)) ≤ (ρ⁻¹) ^ 2 := by
  obtain ⟨η₀, hη₀, hbound⟩ :=
    unitOneSplitStaticRadiusBound_of_oriented_surface_production_general.{u} hdim hsurface A
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη X ha hN hsplit hstatic ρ hρ s hs htime y hy
  exact RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound X.data.S
    hη.1 (hbound η hη X ha hN hsplit hstatic) hρ hs htime hy

end RicciFlow.Bamler.Structure

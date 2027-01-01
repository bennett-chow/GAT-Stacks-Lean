/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.InteriorSplitStaticCounterexamples
import RicciFlow.Bamler.Structure.RegularOrientedNormalization
import RicciFlow.Bamler.Structure.UnitGeometricRegularity

/-! # The actual unit branch with only surface production remaining

Interior-pole replacement, orientation-cover kernel construction, test
transport, actual good-scale selection and canonical rescaling are derived.
The single remaining mathematical input constructs the actual oriented
unit-curvature two-link with W from these SAME transformed source rows.
The common model/source universe scope is explicit in the native interface.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual native unit one-coordinate/static radius theorem, conditional
ONLY on the oriented geometric surface producer. No normalization, endpoint,
local-I, lifted-kernel, covering formula or target radius hypothesis remains. -/
theorem unitOneSplitStaticRadiusBound_of_oriented_surface_production
    (hdim : Module.finrank ℝ E = 4)
    (hsurface : UnitOneSplitStaticOrientedSurfaceProduction.{u} E) (A : ℝ) :
    UnitOneSplitStaticRadiusBound.{u} E A := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  by_contra hfail
  obtain ⟨Y, _, htol, _, hregular, _⟩ :=
      exists_regular_counterexample_sequence_of_unit_bound_failure hfail
  obtain ⟨Z⟩ := exists_normalized_counterexamples_on_regular_slabs_common_universe hdim Y
      hregular htol
  obtain ⟨ε, hε, hgap⟩ := exists_negative_entropy_gap_of_actual_oneSplitStatic_counterexamples
    hdim Z.rows Z.tolerance_tendsto
  obtain ⟨L⟩ := hsurface Z.budget Z.budget_nonneg Z.rows Z.orientation Z.selfsimilar
    Z.tolerance_tendsto Z.radius_tendsto
  have hW : L.entropy ≤ -ε := le_of_tendsto L.entropy_converges
    ((L.strictMono.tendsto_atTop.eventually hgap).mono fun _ hi => hi.le)
  exact not_negative_entropy_area_of_orientable_unit_link L.surface L.metric
    L.nonempty L.unit_curvature (by linarith only [hW, hε]) L.area

/-- Strict-radius, two-sided curvature cylinders for the actual original
source and kernel, under that same single geometric surface input. -/
theorem exists_actual_unit_curvature_cylinders_of_oriented_surface_production
    (hdim : Module.finrank ℝ E = 4)
    (hsurface : UnitOneSplitStaticOrientedSurfaceProduction.{u} E) (A : ℝ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
      X.kernelStart ≤ splittingStart X.time η 1 → -A ≤ X.entropy →
      X.oneSplit η → X.almostStatic η →
      ∀ ρ ∈ Ioo 0 η, ∀ s ∈ X.domain.carrier,
        s ∈ Icc (X.time - ρ ^ 2) (X.time + ρ ^ 2) →
        ∀ y ∈ riemannianBallOf (X.data.S.base.metric X.time) X.data.basepoint ρ,
          Real.sqrt (Tensor0SBundle.normSq0S (X.data.S.base.metric s) y 4
            (metricRm04At (X.data.S.base.metric s) y)) ≤ (ρ⁻¹) ^ 2 := by
  obtain ⟨η₀, hη₀, hbound⟩ := unitOneSplitStaticRadiusBound_of_oriented_surface_production hdim
      hsurface A
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη X ha hN hsplit hstatic ρ hρ s hs htime y hy
  exact RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound X.data.S
    hη.1 (hbound η hη X ha hN hsplit hstatic) hρ hs htime hy

end RicciFlow.Bamler.Structure

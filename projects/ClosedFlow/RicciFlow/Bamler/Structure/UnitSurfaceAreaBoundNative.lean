/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.UnitSurfaceOnlyRegularityGeneral

/-! # The one-sided link-area route to the unit radius theorem

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_reg_codim_4` after `Prop_eps_reg_codim_4_weaker` (lines 6038–6043),
uses the identity `area(N) = 4π e^W` for the two-dimensional link. Only the
inequality `area(C) ≤ 4π e^W` for one nonempty closed oriented unit-curvature
component is needed for the contradiction with `W < 0`. That inequality
follows from a one-sided mass argument on one regular time slice (see
the project notes, "The amount
of link volume needed for the contradiction").

This file replaces the equality field by that inequality. The resulting
producer `UnitOneSplitStaticOrientedSurfaceBoundProduction` is implied by the
earlier `UnitOneSplitStaticOrientedSurfaceProduction`, and it still yields the
native unit radius bound and two-sided curvature cylinders. Constructing the
bounded surface from the normalized rows remains the open geometric step.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An actual closed nonempty orientable unit-curvature surface cannot have
area at most `exp W` times the unit two-sphere area for a negative entropy `W`. -/
theorem not_negative_entropy_area_le_of_orientable_unit_link
    (N : ClosedOrientedManifold.{u} 2)
    (g : SmoothRiemannianMetric (𝓡 2) N.Carrier)
    (hne : Nonempty N.Carrier) (hcurv : RicciFlow.Geometry.UnitSurfaceCurvature N g)
    {W : ℝ} (hW : W < 0)
    (harea : riemannianVolumeMeasure (𝓡 2) N.Carrier g Set.univ ≤
      ENNReal.ofReal (Real.exp W * (4 * Real.pi))) : False := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hlower :=
    RicciFlow.Geometry.four_pi_le_riemannianVolume_of_nonempty_orientable_unit_surface
      N g hcurv hne
  have hpositive : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hstrict : Real.exp W * (4 * Real.pi) < 4 * Real.pi :=
    mul_lt_of_lt_one_left hpositive (Real.exp_lt_one_iff.mpr hW)
  have hstrict' : ENNReal.ofReal (Real.exp W * (4 * Real.pi)) <
      ENNReal.ofReal (4 * Real.pi) :=
    (ENNReal.ofReal_lt_ofReal_iff hpositive).mpr hstrict
  exact not_lt_of_ge (hlower.trans harea) hstrict'

/-- The one-sided geometric output of the orientable cone argument. The
entropy is the limit on an explicit subsequence of the given actual bad rows;
one actual closed oriented unit-curvature surface (a link component) has area
at most `exp entropy` times `4π`. -/
structure OrientedUnitSurfaceEntropyBound {A : ℝ}
    (X : ℕ → UnitOneSplitStaticCounterexample.{u} E A) where
  /-- The selected source subsequence. -/
  subsequence : ℕ → ℕ
  /-- Source order is retained. -/
  strictMono : StrictMono subsequence
  /-- The limit of the original source Nash entropies. -/
  entropy : ℝ
  /-- The limit is tied to the specified original rows. -/
  entropy_converges : Tendsto (fun i => (X (subsequence i)).source.entropy) atTop (𝓝 entropy)
  /-- The actual closed oriented two-dimensional surface. -/
  surface : ClosedOrientedManifold.{u} 2
  /-- Its actual Riemannian metric. -/
  metric : SmoothRiemannianMetric (𝓡 2) surface.Carrier
  /-- The surface is nonempty. -/
  nonempty : Nonempty surface.Carrier
  /-- Unit sectional curvature in the standard curvature convention. -/
  unit_curvature : RicciFlow.Geometry.UnitSurfaceCurvature surface metric
  /-- The one-sided normalized entropy/area inequality. -/
  area_le : riemannianVolumeMeasure (𝓡 2) surface.Carrier metric Set.univ ≤
    ENNReal.ofReal (Real.exp entropy * (4 * Real.pi))

/-- The equality output gives the one-sided output on the same rows. -/
def OrientedUnitSurfaceEntropyLimit.toBound {A : ℝ}
    {X : ℕ → UnitOneSplitStaticCounterexample.{u} E A}
    (L : OrientedUnitSurfaceEntropyLimit X) : OrientedUnitSurfaceEntropyBound X where
  subsequence := L.subsequence
  strictMono := L.strictMono
  entropy := L.entropy
  entropy_converges := L.entropy_converges
  surface := L.surface
  metric := L.metric
  nonempty := L.nonempty
  unit_curvature := L.unit_curvature
  area_le := L.area.le

/-- The one-sided oriented unit-link producer on exactly the oriented,
selfsimilar normalized rows of `UnitOneSplitStaticOrientedSurfaceProduction`. -/
def UnitOneSplitStaticOrientedSurfaceBoundProduction (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ A' : ℝ, 0 ≤ A' → ∀ Y : ℕ → UnitOneSplitStaticCounterexample.{u} E A',
    (∀ i, ManifoldOrientation 𝓘(ℝ, E) (Y i).source.data.M 4) →
    (∀ i, IsAlmostSelfsimilar (Y i).source.data.S (Y i).source.kernel
      (Y i).source.time (Y i).tolerance 1 (Y i).source.data.basepoint) →
    Tendsto (fun i => (Y i).tolerance) atTop (𝓝 0) →
    Tendsto (fun i => (Y i).source.radius) atTop (𝓝 0) →
    Nonempty (OrientedUnitSurfaceEntropyBound Y)

/-- The equality producer implies the one-sided producer. -/
theorem unitOneSplitStaticOrientedSurfaceBoundProduction_of_surfaceProduction
    (hsurface : UnitOneSplitStaticOrientedSurfaceProduction.{u} E) :
    UnitOneSplitStaticOrientedSurfaceBoundProduction.{u} E := by
  intro _ A' hA' Y hor hself htol hrad
  obtain ⟨L⟩ := hsurface A' hA' Y hor hself htol hrad
  exact ⟨L.toBound⟩

/-- The actual unit radius branch from the one-sided surface producer, with
independent source and model universes. -/
theorem unitOneSplitStaticRadiusBound_of_oriented_surface_bound_production
    (hdim : Module.finrank ℝ E = 4)
    (hsurface : UnitOneSplitStaticOrientedSurfaceBoundProduction.{max u uE} E) (A : ℝ) :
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
  obtain ⟨L⟩ := hsurface hdim Z.budget Z.budget_nonneg Z.rows Z.orientation Z.selfsimilar
    Z.tolerance_tendsto Z.radius_tendsto
  have hW : L.entropy ≤ -ε := le_of_tendsto L.entropy_converges
    ((L.strictMono.tendsto_atTop.eventually hgap).mono fun _ hi => hi.le)
  exact not_negative_entropy_area_le_of_orientable_unit_link L.surface L.metric
    L.nonempty L.unit_curvature (by linarith only [hW, hε]) L.area_le

/-- Strict-radius, two-sided actual curvature cylinders on the original source
from the one-sided surface producer. -/
theorem exists_actual_unit_curvature_cylinders_of_oriented_surface_bound_production
    (hdim : Module.finrank ℝ E = 4)
    (hsurface : UnitOneSplitStaticOrientedSurfaceBoundProduction.{max u uE} E) (A : ℝ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
      X.kernelStart ≤ splittingStart X.time η 1 → -A ≤ X.entropy →
      X.oneSplit η → X.almostStatic η →
      ∀ ρ ∈ Ioo 0 η, ∀ s ∈ X.domain.carrier,
        s ∈ Icc (X.time - ρ ^ 2) (X.time + ρ ^ 2) →
        ∀ y ∈ riemannianBallOf (X.data.S.base.metric X.time) X.data.basepoint ρ,
          Real.sqrt (Tensor0SBundle.normSq0S (X.data.S.base.metric s) y 4
            (metricRm04At (X.data.S.base.metric s) y)) ≤ (ρ⁻¹) ^ 2 := by
  obtain ⟨η₀, hη₀, hbound⟩ :=
    unitOneSplitStaticRadiusBound_of_oriented_surface_bound_production.{u} hdim hsurface A
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη X ha hN hsplit hstatic ρ hρ s hs htime y hy
  exact RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound X.data.S
    hη.1 (hbound η hη X ha hN hsplit hstatic) hρ hs htime hy

end RicciFlow.Bamler.Structure

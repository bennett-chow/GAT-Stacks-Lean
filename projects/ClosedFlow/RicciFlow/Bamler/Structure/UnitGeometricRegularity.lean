/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitSplitStaticReduction
import RicciFlow.Bamler.Structure.UnitEndpointEntropyGap

/-! # The one-coordinate unit reduction with the endpoint input discharged

The actual almost-static bad rows have a negative entropy gap by Bamler I,
including their original terminal and future carrier faces. Only the explicit
orientation/scale normalization and actual unit-link producers remain open.
The entropy in the link identity belongs to those same transformed rows.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The orientation-cover and scale-selection producer on actual bad rows. -/
def UnitOneSplitStaticNormalizationProduction (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : ℝ) : Prop :=
  Module.finrank ℝ E = 4 → ∀ X : ℕ → UnitOneSplitStaticCounterexample.{u} E A,
    StrictAnti (fun i => (X i).tolerance) →
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    Tendsto (fun i => (X i).source.radius) atTop (𝓝 0) →
    Nonempty (NormalizedOneSplitStaticCounterexamples X)

/-- The actual oriented unit-link producer, with entropy from these SAME
normalized source rows. This is the second, still-open geometric producer. -/
def UnitOneSplitStaticOrientedSurfaceProduction (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ A' : ℝ, 0 ≤ A' → ∀ Y : ℕ → UnitOneSplitStaticCounterexample.{u} E A',
    (∀ i, ManifoldOrientation 𝓘(ℝ, E) (Y i).source.data.M 4) →
    (∀ i, IsAlmostSelfsimilar (Y i).source.data.S (Y i).source.kernel
      (Y i).source.time (Y i).tolerance 1 (Y i).source.data.basepoint) →
    Tendsto (fun i => (Y i).tolerance) atTop (𝓝 0) →
    Tendsto (fun i => (Y i).source.radius) atTop (𝓝 0) →
    Nonempty (OrientedUnitSurfaceEntropyLimit Y)

/-- The same actual bad rows have a uniform eventual negative entropy gap,
with no endpoint compatibility or kernel extension premise. -/
theorem exists_negative_entropy_gap_of_actual_oneSplitStatic_counterexamples
    (hdim : Module.finrank ℝ E = 4) {A : ℝ}
    (X : ℕ → UnitOneSplitStaticCounterexample.{u} E A)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, (X i).source.entropy < -ε := by
  obtain ⟨ε, η₀, hε, hη₀, happly⟩ :=
    exists_negative_entropy_gap_of_actual_almostStatic_bad_radius.{u} hdim
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hlim.eventually_lt_const hη₀] with i hi
  exact happly (X i).source (X i).tolerance ⟨(X i).positive, hi⟩
    (X i).kernel_start_before_unit (X i).static (X i).bad_radius

/-- The geometric orientation/normalization and surface producers alone
imply the native unit radius theorem. The endpoint form of I is derived. -/
theorem unitOneSplitStaticRadiusBound_of_geometric_surface_production
    (hdim : Module.finrank ℝ E = 4) {A : ℝ}
    (hgeom : UnitOneSplitStaticSurfaceLimitProduction.{u} E A) :
    UnitOneSplitStaticRadiusBound.{u} E A := by
  classical
  by_contra hfail
  obtain ⟨X, hanti, htol, hradius⟩ := exists_oneSplitStatic_counterexample_sequence hfail
  obtain ⟨Y⟩ := hgeom.normalize hdim X hanti htol hradius
  obtain ⟨ε, hε, hgap⟩ :=
    exists_negative_entropy_gap_of_actual_oneSplitStatic_counterexamples hdim
      Y.rows Y.tolerance_tendsto
  obtain ⟨L⟩ := hgeom.oriented_surface Y.budget Y.budget_nonneg Y.rows
    Y.orientation Y.selfsimilar Y.tolerance_tendsto Y.radius_tendsto
  have hW : L.entropy ≤ -ε :=
    le_of_tendsto L.entropy_converges
      ((L.strictMono.tendsto_atTop.eventually hgap).mono fun _ hi => hi.le)
  exact not_negative_entropy_area_of_orientable_unit_link L.surface L.metric
    L.nonempty L.unit_curvature (by linarith only [hW, hε]) L.area

/-- The actual two-sided cylinder export, with only the still-open
geometric producers as input. All original source time endpoints are retained. -/
theorem exists_actual_unit_oneSplitStatic_curvature_cylinders
    (hdim : Module.finrank ℝ E = 4) {A : ℝ}
    (hgeom : UnitOneSplitStaticSurfaceLimitProduction.{u} E A) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
      X.kernelStart ≤ splittingStart X.time η 1 →
      -A ≤ X.entropy → X.oneSplit η → X.almostStatic η →
      ∀ ρ ∈ Ioo 0 η, ∀ s ∈ X.domain.carrier,
        s ∈ Icc (X.time - ρ ^ 2) (X.time + ρ ^ 2) →
        ∀ y ∈ riemannianBallOf (X.data.S.base.metric X.time) X.data.basepoint ρ,
          Real.sqrt (Tensor0SBundle.normSq0S (X.data.S.base.metric s) y 4
            (metricRm04At (X.data.S.base.metric s) y)) ≤ (ρ⁻¹) ^ 2 := by
  obtain ⟨η₀, hη₀, hbound⟩ :=
    unitOneSplitStaticRadiusBound_of_geometric_surface_production hdim hgeom
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη X ha hN hsplit hstatic ρ hρ s hs htime y hy
  exact RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound X.data.S
    hη.1 (hbound η hη X ha hN hsplit hstatic) hρ hs htime hy

/-- A sufficiently small entropy budget gives an unconditional unit radius
bound from the literal source tests, including the original future carrier.
No surface, orientation, endpoint or limit hypothesis is assumed. -/
theorem exists_small_entropy_budget_actual_unit_radius_bound
    (hdim : Module.finrank ℝ E = 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : ℝ, A ≤ ε → UnitOneSplitStaticRadiusBound.{u} E A := by
  obtain ⟨ε, η₀, hε, hη₀, happly⟩ :=
    exists_negative_entropy_gap_of_actual_almostStatic_bad_radius.{u} hdim
  refine ⟨ε, hε, ?_⟩
  intro A hA
  refine ⟨η₀ / 2, by positivity, ?_⟩
  intro η hη X ha hN hsplit hstatic
  by_contra hb
  let C : UnitOneSplitStaticCounterexample.{u} E A :=
    ⟨η, hη.1, hstatic.epsilon_lt_one, X, ha, hN, hsplit, hstatic, lt_of_not_ge hb⟩
  have hneg := happly X η ⟨hη.1, by linarith only [hη.2, hη₀]⟩
    C.kernel_start_before_unit hstatic C.bad_radius
  linarith only [hneg, hA, hN]

/-- Uniform low-entropy control on the literal original almost-static
sources. Both constants precede the entropy budget and the manifold. No
splitting, orientation, limit or endpoint input is required. -/
theorem exists_small_entropy_budget_actual_static_curvature_control
    (hdim : Module.finrank ℝ E = 4) :
    ∃ ε η₀ : ℝ, 0 < ε ∧ 0 < η₀ ∧ ∀ A ∈ Icc 0 ε,
      ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
        X.kernelStart ≤ splittingStart X.time η 1 → -A ≤ X.entropy →
        X.almostStatic η → ENNReal.ofReal η ≤ X.radius ∧
          ∀ ρ ∈ Ioo 0 η, ∀ s ∈ X.domain.carrier,
            s ∈ Icc (X.time - ρ ^ 2) (X.time + ρ ^ 2) →
            ∀ y ∈ riemannianBallOf (X.data.S.base.metric X.time) X.data.basepoint ρ,
              Real.sqrt (Tensor0SBundle.normSq0S (X.data.S.base.metric s) y 4
                (metricRm04At (X.data.S.base.metric s) y)) ≤ (ρ⁻¹) ^ 2 := by
  obtain ⟨ε, η₁, hε, hη₁, happly⟩ :=
    exists_negative_entropy_gap_of_actual_almostStatic_bad_radius.{u} hdim
  refine ⟨ε, η₁ / 2, hε, by positivity, ?_⟩
  intro A hA η hη X ha hN hstatic
  have hbefore : X.kernelStart ≤ X.time - 1 := by
    have hi : 1 ≤ η⁻¹ := (one_le_inv₀ hstatic.epsilon_pos).mpr hstatic.epsilon_lt_one.le
    simp only [splittingStart, one_pow, mul_one] at ha
    linarith only [ha, hi]
  have hR : ENNReal.ofReal η ≤ X.radius := by
    by_contra hb
    have hneg := happly X η ⟨hη.1, by linarith only [hη.2, hη₁]⟩
      hbefore hstatic (lt_of_not_ge hb)
    linarith only [hneg, hA.2, hN]
  refine ⟨hR, ?_⟩
  intro ρ hρ s hs htime y hy
  exact RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound X.data.S
    hη.1 hR hρ hs htime hy

end RicciFlow.Bamler.Structure

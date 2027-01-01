/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Bamler.Structure.SphericalLinkContradiction
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import Mathlib.Topology.Covering.Basic

/-! # The native four-dimensional one-coordinate static reduction

The remaining geometric input is stated as production of an actual closed
nonempty oriented unit-curvature surface with the normalized area of the
entropy limit of the same normalized lifted and scale-selected bad rows.
This module proves the resulting
uniform radius and two-sided strict-radius cylinder implications. It does not
claim to construct this surface, to prove the orientation-double-cover step,
or to derive the needed cone limit from Proposition 17.3.

A separate local-slab form of Bamler I handles the receiving endpoint profile.
Its curvature radius is always that of the original full source interval.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Topology
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The endpoint/local-kernel form of the established Bamler I unit entropy
regularity theorem needed by the literal receiving source contract. This
interface does not constrain the supplied kernel outside its actual slab. -/
def UnitSlabEntropyRegularity (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ X : ClosedUnitRicciSource.{u} E,
    X.kernelStart ≤ X.time - 1 → Icc (X.time - 1) X.time ⊆ X.domain.carrier →
    -ε ≤ X.entropy → ENNReal.ofReal ε ≤ X.radius

/-- The explicit endpoint compatibility premise. It is not inferred here
from bare IsSolutionOn and interior regularity. It requires native Ricci
geometry on the same original carrier, including its endpoints. -/
def ClosedUnitSourceEndpointCompatibility (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ X : ClosedUnitRicciSource.{u} E,
    RicciFlow.Geometry.Flow.IsRicciFlowOn X.data.S.base.metric X.domain.carrier

/-- The remaining endpoint premise supplies the local-slab I interface.
Kernel compatibility is proved by overlap uniqueness, not assumed. -/
theorem unitSlabEntropyRegularity_of_endpointCompatibility
    (hdim : Module.finrank ℝ E = 4) (hendpoint : ClosedUnitSourceEndpointCompatibility.{u} E) :
    UnitSlabEntropyRegularity.{u} E := by
  obtain ⟨ε, hε, hregularity⟩ := exists_native_unit_slab_entropy_regularity.{u} hdim
  exact ⟨ε, hε, fun X => hregularity X (hendpoint X)⟩

/-- The minimal geometric output used at the end of the orientable cone
argument. The entropy is the limit on an explicit subsequence of the given
actual bad source rows; its normalized area is that of the supplied actual
oriented unit-curvature surface. Constructing this output remains open. -/
structure OrientedUnitSurfaceEntropyLimit {A : ℝ}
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
  /-- The exact normalized entropy/area identity. -/
  area : riemannianVolumeMeasure (𝓡 2) surface.Carrier metric Set.univ =
    ENNReal.ofReal (Real.exp entropy * (4 * Real.pi))

/-- A genuine finite Riemannian cover followed by positive parabolic scaling.
The complete source carrier, pole, metric, supplied kernel measures and the
one-pole or two-pole density law are retained. Base and lifted entropies are not
identified. -/
structure ParabolicCoverComparison
    (X Y : ClosedUnitRicciSource.{u} E) where
  /-- The positive metric scaling factor. -/
  scale : ℝ
  /-- Scaling preserves time order. -/
  scale_pos : 0 < scale
  /-- The actual map from the lifted source manifold to the selected base row. -/
  cover : Y.data.M → X.data.M
  /-- The actual source map is a covering. -/
  covering : IsCoveringMap cover
  /-- Every base point is represented. -/
  surjective : Function.Surjective cover
  /-- The cover is smooth and locally invertible in the given models. -/
  localDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ cover
  /-- The cover has degree at most two; identity covers are allowed. -/
  fibers : ∀ x, (cover ⁻¹' {x}).Finite ∧ (cover ⁻¹' {x}).ncard ≤ 2
  /-- The chosen poles correspond. -/
  pole : cover Y.data.basepoint = X.data.basepoint
  /-- The full actual carrier is transported, including its forward portion. -/
  time_domain : (fun t => X.time + (t - Y.time) / scale) ⁻¹' X.domain.carrier =
    Y.domain.carrier
  /-- The supplied kernel slabs correspond at their lower endpoints. -/
  kernel_start : X.time + (Y.kernelStart - Y.time) / scale = X.kernelStart
  /-- The original metrics agree under the covering and parabolic scaling. -/
  metric : ∀ t ∈ Y.domain.carrier, ∀ y : Y.data.M, ∀ v w : TangentSpace 𝓘(ℝ, E) y,
    (Y.data.S.base.metric t).inner y v w =
      scale * (X.data.S.base.metric (X.time + (t - Y.time) / scale)).inner (cover y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) cover y v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) cover y w)
  /-- The actual original radius obeys the covering/scaling relation. -/
  radius : Y.radius = ENNReal.ofReal (Real.sqrt scale) * X.radius
  /-- Either the single lifted pole, or the SUM of the two lifted pole
  densities, is the parabolic pullback of the base density. -/
  kernel_lift_law :
    (Function.Injective cover ∧
      ∀ s ∈ Ico Y.kernelStart Y.time, ∀ y : Y.data.M,
        Y.kernel Y.data.basepoint Y.time y s =
          scale ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            X.kernel X.data.basepoint X.time (cover y)
              (X.time + (s - Y.time) / scale)) ∨
    (∃ p' : Y.data.M, p' ≠ Y.data.basepoint ∧ cover p' = X.data.basepoint ∧
      ∀ s ∈ Ico Y.kernelStart Y.time, ∀ y : Y.data.M,
        Y.kernel Y.data.basepoint Y.time y s + Y.kernel p' Y.time y s =
          scale ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            X.kernel X.data.basepoint X.time (cover y)
              (X.time + (s - Y.time) / scale))

/-- Normalized orientable bad rows, actually related to a selected subsequence
of the input rows by the finite-cover/scaling comparison. The new budget and
new entropies are allowed to differ from their base values. -/
structure NormalizedOneSplitStaticCounterexamples {A : ℝ}
    (X : ℕ → UnitOneSplitStaticCounterexample.{u} E A) where
  /-- The entropy budget after lifting and scale selection. -/
  budget : ℝ
  /-- The new budget is a legitimate nonnegative finite budget. -/
  budget_nonneg : 0 ≤ budget
  /-- The actual lifted and scale-selected bad source rows. -/
  rows : ℕ → UnitOneSplitStaticCounterexample.{u} E budget
  /-- The selected input row indices. -/
  subsequence : ℕ → ℕ
  /-- Input source order is retained. -/
  strictMono : StrictMono subsequence
  /-- Every output row is related to its selected actual input. -/
  comparison : ∀ i, ParabolicCoverComparison (X (subsequence i)).source (rows i).source
  /-- Physical pole times are normalized only on the transformed rows. -/
  pole_time : ∀ i, (rows i).source.time = 0
  /-- Orientations are constructed on the actual transformed source manifolds. -/
  orientation : ∀ i, ManifoldOrientation 𝓘(ℝ, E) (rows i).source.data.M 4
  /-- Scale selection gives selfsimilarity on these same rows. -/
  selfsimilar : ∀ i, IsAlmostSelfsimilar (rows i).source.data.S (rows i).source.kernel
    (rows i).source.time (rows i).tolerance 1 (rows i).source.data.basepoint
  /-- The transformed test tolerances tend to zero. -/
  tolerance_tendsto : Tendsto (fun i => (rows i).tolerance) atTop (𝓝 0)

/-- Radius collapse on the transformed actual bad rows is derived from their
failure tolerances, not supplied as an extra normalization premise. -/
theorem NormalizedOneSplitStaticCounterexamples.radius_tendsto
    {A : ℝ} {X : ℕ → UnitOneSplitStaticCounterexample.{u} E A}
    (Y : NormalizedOneSplitStaticCounterexamples X) :
    Tendsto (fun i => (Y.rows i).source.radius) atTop (𝓝 0) :=
  UnitOneSplitStaticCounterexample.radius_tendsto_zero Y.rows Y.tolerance_tendsto

/-- The two unresolved geometric producers in the four-dimensional reduction:
first perform the orientation-cover and scale-selection steps with actual
source comparison laws, then construct the oriented unit-curvature surface
with W from those SAME transformed rows. No equality of base and lifted
pointed entropies is assumed. -/
structure UnitOneSplitStaticSurfaceLimitProduction (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : ℝ) : Prop where
  /-- Orientation and scale selection on actual bad rows. -/
  normalize : Module.finrank ℝ E = 4 →
    ∀ X : ℕ → UnitOneSplitStaticCounterexample.{u} E A,
      StrictAnti (fun i => (X i).tolerance) →
      Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
      Tendsto (fun i => (X i).source.radius) atTop (𝓝 0) →
      Nonempty (NormalizedOneSplitStaticCounterexamples X)
  /-- The actual oriented static/selfsimilar cone-link output. -/
  oriented_surface : ∀ A' : ℝ, 0 ≤ A' → ∀ Y : ℕ → UnitOneSplitStaticCounterexample.{u} E A',
    (∀ i, ManifoldOrientation 𝓘(ℝ, E) (Y i).source.data.M 4) →
    (∀ i, IsAlmostSelfsimilar (Y i).source.data.S (Y i).source.kernel
      (Y i).source.time (Y i).tolerance 1 (Y i).source.data.basepoint) →
    Tendsto (fun i => (Y i).tolerance) atTop (𝓝 0) →
    Tendsto (fun i => (Y i).source.radius) atTop (𝓝 0) →
    Nonempty (OrientedUnitSurfaceEntropyLimit Y)

/-- The local-slab I interface gives the negative entropy gap on the literal
receiving rows, with the supplied kernel and full original radius retained. -/
theorem exists_negative_entropy_gap_of_unit_slab_regularity
    (hI : UnitSlabEntropyRegularity.{u} E) {A : ℝ}
    (X : ℕ → UnitOneSplitStaticCounterexample.{u} E A)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, (X i).source.entropy < -ε := by
  obtain ⟨ε, hε, hregularity⟩ := hI
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hlim.eventually_lt_const hε] with i hi
  by_contra hn
  have hbound := hregularity (X i).source (X i).kernel_start_before_unit
    (ClosedUnitRicciSource.unit_slab (X i).static) (le_of_not_gt hn)
  exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal hi.le).trans hbound)) (X i).bad_radius

/-- The geometrically stated missing surface producer and the separately
stated local-slab endpoint form of I imply the native uniform one-coordinate
static radius theorem. Normalization and surface production remain explicit
hypotheses; no radius lower bound is an input. -/
theorem unitOneSplitStaticRadiusBound_of_surfaceLimitProduction
    (hdim : Module.finrank ℝ E = 4) (hI : UnitSlabEntropyRegularity.{u} E)
    {A : ℝ} (hgeom : UnitOneSplitStaticSurfaceLimitProduction.{u} E A) :
    UnitOneSplitStaticRadiusBound.{u} E A := by
  classical
  by_contra hfail
  obtain ⟨X, hanti, htol, hradius⟩ := exists_oneSplitStatic_counterexample_sequence hfail
  obtain ⟨Y⟩ := hgeom.normalize hdim X hanti htol hradius
  obtain ⟨ε, hε, hgap⟩ := exists_negative_entropy_gap_of_unit_slab_regularity
    hI Y.rows Y.tolerance_tendsto
  obtain ⟨L⟩ := hgeom.oriented_surface Y.budget Y.budget_nonneg Y.rows Y.orientation Y.selfsimilar
    Y.tolerance_tendsto Y.radius_tendsto
  have hW : L.entropy ≤ -ε :=
    le_of_tendsto L.entropy_converges
      ((L.strictMono.tendsto_atTop.eventually hgap).mono fun _ hi => hi.le)
  exact not_negative_entropy_area_of_orientable_unit_link L.surface L.metric
    L.nonempty L.unit_curvature (by linarith only [hW, hε]) L.area

/-- The same native threshold bounds the actual Riemann tensor on every
strictly smaller two-sided cylinder in the original full source interval. -/
theorem exists_unit_oneSplitStatic_curvature_cylinders_of_surfaceLimitProduction
    (hdim : Module.finrank ℝ E = 4) (hI : UnitSlabEntropyRegularity.{u} E)
    {A : ℝ} (hgeom : UnitOneSplitStaticSurfaceLimitProduction.{u} E A) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
      X.kernelStart ≤ splittingStart X.time η 1 →
      -A ≤ X.entropy → X.oneSplit η → X.almostStatic η →
      ∀ ρ ∈ Ioo 0 η, ∀ s ∈ X.domain.carrier,
        s ∈ Icc (X.time - ρ ^ 2) (X.time + ρ ^ 2) →
        ∀ y ∈ riemannianBallOf (X.data.S.base.metric X.time) X.data.basepoint ρ,
          Real.sqrt (Tensor0SBundle.normSq0S (X.data.S.base.metric s) y 4
            (metricRm04At (X.data.S.base.metric s) y)) ≤ (ρ⁻¹) ^ 2 := by
  obtain ⟨η₀, hη₀, hbound⟩ :=
    unitOneSplitStaticRadiusBound_of_surfaceLimitProduction hdim hI hgeom
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη X ha hN hsplit hstatic ρ hρ s hs htime y hy
  exact RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound X.data.S
    hη.1 (hbound η hη X ha hN hsplit hstatic) hρ hs htime hy

/-- For a sufficiently small entropy budget, the local-slab I theorem alone
gives the desired unit radius implication. No splitting rank improvement,
static limit, orientation reduction or surface producer is used. -/
theorem exists_small_entropy_budget_unit_oneSplitStatic_radius_bound
    (hI : UnitSlabEntropyRegularity.{u} E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : ℝ, A ≤ ε → UnitOneSplitStaticRadiusBound.{u} E A := by
  obtain ⟨ε, hε, hregularity⟩ := hI
  refine ⟨ε, hε, ?_⟩
  intro A hA
  refine ⟨ε, hε, ?_⟩
  intro η hη X ha hN _hsplit hstatic
  have hi : 1 ≤ η⁻¹ := (one_le_inv₀ hstatic.epsilon_pos).mpr hstatic.epsilon_lt_one.le
  have hstart : X.kernelStart ≤ X.time - 1 := by
    simp only [splittingStart, one_pow, mul_one] at ha
    linarith only [ha, hi]
  have hcurv := hregularity X hstart (ClosedUnitRicciSource.unit_slab hstatic)
    ((neg_le_neg hA).trans hN)
  exact (ENNReal.ofReal_le_ofReal hη.2).trans hcurv

end RicciFlow.Bamler.Structure

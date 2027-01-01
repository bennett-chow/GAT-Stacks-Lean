/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop17LinkGaussianMass
import RicciFlow.Bamler.Structure.UnitSurfaceAreaBoundNative

/-! # The link-area bound from one-sided Gaussian mass on the cone product

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof that
`Prop_eps_reg_codim_4_weaker` implies `Prop_reg_codim_4`: on the regular part of
the limit of the normalized rows, the flow is the constant flow on
`C(N) × ℝ` with `f_∞ = W + (r² + y²)/(4τ)`. Transporting compactly supported
tests valued in `[0,1]` to late rows bounds the macro mass of each bounded
piece `N × (1/R, R) × (-R, R)` of the cone product by one, since each row
measure is a probability. See
the project notes,
"The amount of link volume needed for the contradiction".

This file packages that one-sided mass output for one link component and
derives the area inequality, hence the one-sided surface producer of
`UnitSurfaceAreaBoundNative`. Constructing the mass output from the rows (the
F-limit, the Δ = 3 cone theorem, unit curvature, orientation and the test
transport) remains the open geometric producer.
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

/- The Riemannian volume measure of the foundation uses the Borel structure. -/
private local instance (N : ClosedOrientedManifold.{u} 2) : MeasurableSpace N.Carrier :=
  borel N.Carrier
private local instance (N : ClosedOrientedManifold.{u} 2) : BorelSpace N.Carrier := ⟨rfl⟩

/-- One-sided macro mass on the cone product over one actual closed oriented
unit-curvature link component. The entropy is the limit along an explicit
subsequence of the given rows, and it is the same `W` in the macro density. -/
structure OrientedUnitLinkGaussianMass {A : ℝ}
    (X : ℕ → UnitOneSplitStaticCounterexample.{u} E A) where
  /-- The selected source subsequence. -/
  subsequence : ℕ → ℕ
  /-- Source order is retained. -/
  strictMono : StrictMono subsequence
  /-- The limit of the original source Nash entropies. -/
  entropy : ℝ
  /-- The limit is tied to the specified original rows. -/
  entropy_converges : Tendsto (fun i => (X (subsequence i)).source.entropy) atTop (𝓝 entropy)
  /-- The actual closed oriented two-dimensional link component. -/
  surface : ClosedOrientedManifold.{u} 2
  /-- Its actual Riemannian metric. -/
  metric : SmoothRiemannianMetric (𝓡 2) surface.Carrier
  /-- The link is nonempty. -/
  nonempty : Nonempty surface.Carrier
  /-- Unit sectional curvature in the standard curvature convention. -/
  unit_curvature : RicciFlow.Geometry.UnitSurfaceCurvature surface metric
  /-- The age of the regular time slice. -/
  age : ℝ
  /-- The slice is in the strict past. -/
  age_pos : 0 < age
  /-- Each bounded piece of the cone product has macro mass at most one. -/
  mass_le : ∀ R : ℝ, 1 < R →
    ∫⁻ p in Set.univ ×ˢ (Set.Ioo (1 / R) R ×ˢ Set.Ioo (-R) R),
      ENNReal.ofReal (gaussianConeDensity entropy age p.2.1 p.2.2)
      ∂((riemannianVolumeMeasure (𝓡 2) surface.Carrier metric).prod
        (MeasureTheory.volume.prod MeasureTheory.volume)) ≤ 1

/-- The one-sided mass output gives the one-sided area output on the same rows. -/
def OrientedUnitLinkGaussianMass.toBound {A : ℝ}
    {X : ℕ → UnitOneSplitStaticCounterexample.{u} E A}
    (L : OrientedUnitLinkGaussianMass X) : OrientedUnitSurfaceEntropyBound X where
  subsequence := L.subsequence
  strictMono := L.strictMono
  entropy := L.entropy
  entropy_converges := L.entropy_converges
  surface := L.surface
  metric := L.metric
  nonempty := L.nonempty
  unit_curvature := L.unit_curvature
  area_le := by
    have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := 𝓡 2) (M := L.surface.Carrier) L.metric
    exact area_le_of_gaussian_cone_mass _ L.age_pos L.mass_le

/-- The one-sided cone-mass producer on exactly the oriented, selfsimilar
normalized rows of `UnitOneSplitStaticOrientedSurfaceProduction`. -/
def UnitOneSplitStaticOrientedLinkMassProduction (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ A' : ℝ, 0 ≤ A' → ∀ Y : ℕ → UnitOneSplitStaticCounterexample.{u} E A',
    (∀ i, ManifoldOrientation 𝓘(ℝ, E) (Y i).source.data.M 4) →
    (∀ i, IsAlmostSelfsimilar (Y i).source.data.S (Y i).source.kernel
      (Y i).source.time (Y i).tolerance 1 (Y i).source.data.basepoint) →
    Tendsto (fun i => (Y i).tolerance) atTop (𝓝 0) →
    Tendsto (fun i => (Y i).source.radius) atTop (𝓝 0) →
    Nonempty (OrientedUnitLinkGaussianMass Y)

/-- The cone-mass producer implies the one-sided surface producer. -/
theorem unitOneSplitStaticOrientedSurfaceBoundProduction_of_linkMassProduction
    (hmass : UnitOneSplitStaticOrientedLinkMassProduction.{u} E) :
    UnitOneSplitStaticOrientedSurfaceBoundProduction.{u} E := by
  intro hdim A' hA' Y hor hself htol hrad
  obtain ⟨L⟩ := hmass hdim A' hA' Y hor hself htol hrad
  exact ⟨L.toBound⟩

/-- The actual unit radius branch from the one-sided cone-mass producer. -/
theorem unitOneSplitStaticRadiusBound_of_oriented_link_mass_production
    (hdim : Module.finrank ℝ E = 4)
    (hmass : UnitOneSplitStaticOrientedLinkMassProduction.{max u uE} E) (A : ℝ) :
    UnitOneSplitStaticRadiusBound.{u} E A :=
  unitOneSplitStaticRadiusBound_of_oriented_surface_bound_production.{u} hdim
    (unitOneSplitStaticOrientedSurfaceBoundProduction_of_linkMassProduction hmass) A

end RicciFlow.Bamler.Structure

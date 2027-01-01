/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop17LinkMassReduction
import RicciFlow.Bamler.Structure.Prop17ConeTestMass
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # Cone charts with compact-test convergence give the one-sided cone mass

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the reduction following
`Prop_eps_reg_codim_4_weaker` (around lines 6011–6043), together with the smooth
convergence on the regular part from Section 9: on the regular part of the limit
of the normalized rows, the flow is the constant flow on `C(N) × ℝ` with
`f_∞ = W + (r² + y²)/(4τ)`, and the actual row conjugate measures converge to the
Gaussian macro measure against compactly supported tests.

This file isolates that open geometric content as row-level cone charts on the
open cone product `N × (0,∞) × ℝ`, with compact-test convergence of the pushed
forward actual row conjugate measures. Since every row measure is a probability,
the limit Gaussian measure has total mass at most one, which gives the one-sided
mass output of `Prop17LinkMassReduction`. Constructing the charts (the F-limit,
the Δ = 3 cone theorem and the link geometry) remains open.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology
open RicciFlow.Analysis.Heat.Evolving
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
private local instance (N : ClosedOrientedManifold.{u} 2) :
    SecondCountableTopology N.Carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) N.Carrier

/- The conjugate kernel measure of the foundation uses the Borel structure. -/
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The open cone product over a link: positive radial coordinate. -/
def ConeProduct (N : ClosedOrientedManifold.{u} 2) : Type u :=
  {p : N.Carrier × ℝ × ℝ // 0 < p.2.1}

namespace ConeProduct
variable (N : ClosedOrientedManifold.{u} 2)

/-- The subtype topology. -/
instance topologicalSpace : TopologicalSpace (ConeProduct N) :=
  inferInstanceAs (TopologicalSpace {p : N.Carrier × ℝ × ℝ // 0 < p.2.1})

/-- The subtype measurable structure. -/
instance measurableSpace : MeasurableSpace (ConeProduct N) :=
  inferInstanceAs (MeasurableSpace {p : N.Carrier × ℝ × ℝ // 0 < p.2.1})

instance borelSpace : BorelSpace (ConeProduct N) :=
  inferInstanceAs (BorelSpace {p : N.Carrier × ℝ × ℝ // 0 < p.2.1})

instance t2Space : T2Space (ConeProduct N) :=
  inferInstanceAs (T2Space {p : N.Carrier × ℝ × ℝ // 0 < p.2.1})

theorem isOpen_pos : IsOpen {p : N.Carrier × ℝ × ℝ | 0 < p.2.1} :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_snd)

instance locallyCompactSpace : LocallyCompactSpace (ConeProduct N) :=
  (isOpen_pos N).locallyCompactSpace

instance secondCountableTopology : SecondCountableTopology (ConeProduct N) := by
  have : SecondCountableTopology N.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) N.Carrier
  have : SecondCountableTopology (N.Carrier × ℝ × ℝ) := inferInstance
  exact inferInstanceAs
    (SecondCountableTopology ({p | 0 < p.2.1} : Set (N.Carrier × ℝ × ℝ)))

instance metrizableSpace : TopologicalSpace.MetrizableSpace (ConeProduct N) := by
  have : TopologicalSpace.MetrizableSpace N.Carrier :=
    Manifold.metrizableSpace (𝓡 2) N.Carrier
  have : TopologicalSpace.MetrizableSpace (N.Carrier × ℝ × ℝ) := inferInstance
  exact inferInstanceAs
    (TopologicalSpace.MetrizableSpace ({p | 0 < p.2.1} : Set (N.Carrier × ℝ × ℝ)))

/-- The inclusion into the full product. -/
def val : ConeProduct N → N.Carrier × ℝ × ℝ := Subtype.val

theorem measurableEmbedding_val : MeasurableEmbedding (val N) :=
  MeasurableEmbedding.subtype_coe (isOpen_pos N).measurableSet

theorem isOpenEmbedding_val : Topology.IsOpenEmbedding (val N) :=
  (isOpen_pos N).isOpenEmbedding_subtypeVal

end ConeProduct

/-- The Gaussian macro measure on the cone product. -/
def gaussianConeMeasure (N : ClosedOrientedManifold.{u} 2)
    (g : SmoothRiemannianMetric (𝓡 2) N.Carrier) (W τ : ℝ) : Measure (ConeProduct N) :=
  (((riemannianVolumeMeasure (𝓡 2) N.Carrier g).prod (volume.prod volume)).withDensity
    (fun p => ENNReal.ofReal (gaussianConeDensity W τ p.2.1 p.2.2))).comap (ConeProduct.val N)

theorem continuous_gaussianConeDensity (N : ClosedOrientedManifold.{u} 2) (W τ : ℝ) :
    Continuous (fun p : N.Carrier × ℝ × ℝ => gaussianConeDensity W τ p.2.1 p.2.2) := by
  unfold gaussianConeDensity
  fun_prop

instance gaussianConeMeasure.isLocallyFiniteMeasure (N : ClosedOrientedManifold.{u} 2)
    (g : SmoothRiemannianMetric (𝓡 2) N.Carrier) (W τ : ℝ) :
    IsLocallyFiniteMeasure (gaussianConeMeasure N g W τ) := by
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I := 𝓡 2) (M := N.Carrier) g
  have hloc := IsLocallyFiniteMeasure.withDensity_ofReal
    (μ := (riemannianVolumeMeasure (𝓡 2) N.Carrier g).prod (volume.prod volume))
    (continuous_gaussianConeDensity N W τ)
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, hUf⟩ := hloc.finiteAtNhds x.1
  refine ⟨ConeProduct.val N ⁻¹' U,
    (continuous_subtype_val (p := fun p : N.Carrier × ℝ × ℝ => 0 < p.2.1)).continuousAt
      |>.preimage_mem_nhds hU, ?_⟩
  unfold gaussianConeMeasure
  rw [(ConeProduct.measurableEmbedding_val N).comap_apply]
  exact (measure_mono (image_preimage_subset _ _)).trans_lt hUf

instance gaussianConeMeasure.regular (N : ClosedOrientedManifold.{u} 2)
    (g : SmoothRiemannianMetric (𝓡 2) N.Carrier) (W τ : ℝ) :
    (gaussianConeMeasure N g W τ).Regular := inferInstance

/-- Row-level cone charts over one actual closed oriented unit-curvature link
component: actual row slices in the kernel slab, open chart domains in the cone
product, measurable embeddings into the actual row manifolds, and convergence of the
pulled back and pushed forward actual row conjugate measures to the Gaussian macro
measure against every compactly supported test valued in `[0,1]`. -/
structure OrientedUnitLinkConeCharts {A : ℝ}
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
  /-- The actual row slice times. -/
  slice : ℕ → ℝ
  /-- Each slice lies in the supplied kernel slab. -/
  slice_mem : ∀ i, (X (subsequence i)).source.kernelStart ≤ slice i ∧
    slice i ≤ (X (subsequence i)).source.time
  /-- The chart domains. -/
  domain : ℕ → Set (ConeProduct surface)
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The charts into the actual row manifolds. -/
  chart : ∀ i, ConeProduct surface → (X (subsequence i)).source.data.M
  /-- On its domain each chart is a measurable embedding. -/
  chart_embedding : ∀ i, MeasurableEmbedding ((domain i).domRestrict (chart i))
  /-- Compact-test convergence of the actual row conjugate measures. -/
  tests : ∀ h : CompactlySupportedContinuousMap (ConeProduct surface) ℝ, 0 ≤ h →
    (∀ x, h x ≤ 1) → Tendsto (fun i => ∫ x, h x ∂(Measure.map Subtype.val
      ((conjugateKernelMeasure (X (subsequence i)).source.data.S.base.metric
        (X (subsequence i)).source.kernel (X (subsequence i)).source.time
        (X (subsequence i)).source.data.basepoint (slice i)).comap
          ((domain i).domRestrict (chart i))))) atTop
      (𝓝 (∫ x, h x ∂gaussianConeMeasure surface metric entropy age))

namespace OrientedUnitLinkConeCharts
variable {A : ℝ} {X : ℕ → UnitOneSplitStaticCounterexample.{u} E A}

/-- The Gaussian macro measure of the charts has total mass at most one. -/
theorem gaussian_univ_le_one (C : OrientedUnitLinkConeCharts X) :
    gaussianConeMeasure C.surface C.metric C.entropy C.age univ ≤ 1 := by
  refine measure_univ_le_of_tendsto_compact_tests _ _ 1 (fun i => ?_) C.tests
  have hP := (X (C.subsequence i)).source.isKernel.isProbabilityMeasure_conjugate
    (C.slice_mem i).1 (C.slice_mem i).2 le_rfl (X (C.subsequence i)).source.data.basepoint
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    (C.chart_embedding i).comap_apply]
  exact prob_le_one

/-- Each bounded piece of the cone product has macro mass at most one. -/
theorem mass_le (C : OrientedUnitLinkConeCharts X) (R : ℝ) (hR : 1 < R) :
    ∫⁻ p in Set.univ ×ˢ (Set.Ioo (1 / R) R ×ˢ Set.Ioo (-R) R),
      ENNReal.ofReal (gaussianConeDensity C.entropy C.age p.2.1 p.2.2)
      ∂((riemannianVolumeMeasure (𝓡 2) C.surface.Carrier C.metric).prod
        (MeasureTheory.volume.prod MeasureTheory.volume)) ≤ 1 := by
  have hS : MeasurableSet (Set.univ ×ˢ (Set.Ioo (1 / R) R ×ˢ Set.Ioo (-R) R) :
      Set (C.surface.Carrier × ℝ × ℝ)) :=
    MeasurableSet.univ.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hR0 : (0 : ℝ) < 1 / R := by positivity
  have hsub : (Set.univ ×ˢ (Set.Ioo (1 / R) R ×ˢ Set.Ioo (-R) R) :
      Set (C.surface.Carrier × ℝ × ℝ)) ⊆ range (ConeProduct.val C.surface) := by
    rintro p ⟨-, ⟨h1, -⟩, -⟩
    exact ⟨⟨p, hR0.trans h1⟩, rfl⟩
  rw [← withDensity_apply _ hS]
  refine (measure_mono hsub).trans ?_
  refine le_of_eq_of_le ?_ C.gaussian_univ_le_one
  unfold gaussianConeMeasure
  rw [(ConeProduct.measurableEmbedding_val C.surface).comap_apply, image_univ]

/-- The cone charts give the one-sided mass output on the same rows. -/
def toMass (C : OrientedUnitLinkConeCharts X) : OrientedUnitLinkGaussianMass X where
  subsequence := C.subsequence
  strictMono := C.strictMono
  entropy := C.entropy
  entropy_converges := C.entropy_converges
  surface := C.surface
  metric := C.metric
  nonempty := C.nonempty
  unit_curvature := C.unit_curvature
  age := C.age
  age_pos := C.age_pos
  mass_le := C.mass_le

end OrientedUnitLinkConeCharts

/-- The cone-chart producer on exactly the oriented, selfsimilar normalized rows of
`UnitOneSplitStaticOrientedLinkMassProduction`. -/
def UnitOneSplitStaticOrientedConeChartsProduction (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ A' : ℝ, 0 ≤ A' → ∀ Y : ℕ → UnitOneSplitStaticCounterexample.{u} E A',
    (∀ i, ManifoldOrientation 𝓘(ℝ, E) (Y i).source.data.M 4) →
    (∀ i, IsAlmostSelfsimilar (Y i).source.data.S (Y i).source.kernel
      (Y i).source.time (Y i).tolerance 1 (Y i).source.data.basepoint) →
    Tendsto (fun i => (Y i).tolerance) atTop (𝓝 0) →
    Tendsto (fun i => (Y i).source.radius) atTop (𝓝 0) →
    Nonempty (OrientedUnitLinkConeCharts Y)

/-- The cone-chart producer implies the one-sided cone-mass producer. -/
theorem unitOneSplitStaticOrientedLinkMassProduction_of_coneChartsProduction
    (hcharts : UnitOneSplitStaticOrientedConeChartsProduction.{u} E) :
    UnitOneSplitStaticOrientedLinkMassProduction.{u} E := by
  intro hdim A' hA' Y hor hself htol hrad
  obtain ⟨C⟩ := hcharts hdim A' hA' Y hor hself htol hrad
  exact ⟨C.toMass⟩

/-- The actual unit radius branch from the cone-chart producer. -/
theorem unitOneSplitStaticRadiusBound_of_oriented_cone_charts_production
    (hdim : Module.finrank ℝ E = 4)
    (hcharts : UnitOneSplitStaticOrientedConeChartsProduction.{max u uE} E) (A : ℝ) :
    UnitOneSplitStaticRadiusBound.{u} E A :=
  unitOneSplitStaticRadiusBound_of_oriented_link_mass_production.{u} hdim
    (unitOneSplitStaticOrientedLinkMassProduction_of_coneChartsProduction hcharts) A

end RicciFlow.Bamler.Structure

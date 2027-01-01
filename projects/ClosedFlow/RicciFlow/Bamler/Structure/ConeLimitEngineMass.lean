/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngineCone
import RicciFlow.Bamler.Structure.Prop17ConeTestMass

/-! # Total Gaussian mass of the engine limits

The limit Gaussian measure `(4πτ∞)^{-2} e^{-f∞} dg∞` of a static split limit has
total mass at most one, since it is the compact-test limit of probability
measures at slices inside the kernel slabs. Hence the Gaussian cone measure of
the cone layer has mass at most one on `{r > 0}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The limit Gaussian measure on the Borel structure of the limit. -/
def gaussianMeasure (L : SplitStaticLimit k X y t) : @Measure L.Limit (borel L.Limit) :=
  letI : MeasurableSpace L.Limit := borel L.Limit
  (riemannianVolumeMeasure (𝓡 4) L.Limit L.metric).withDensity
    fun x => ENNReal.ofReal ((4 * Real.pi * L.age)⁻¹ ^ 2 * Real.exp (-L.potential x))

/-- The limit Gaussian measure has total mass at most one when the slices lie in
the kernel slabs. -/
theorem gaussianMeasure_univ_le_one (L : SplitStaticLimit k X y t)
    (hslice : ∀ i, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time) :
    L.gaussianMeasure univ ≤ 1 := by
  let : MeasurableSpace L.Limit := borel L.Limit
  have : BorelSpace L.Limit := ⟨rfl⟩
  have : SecondCountableTopology L.Limit :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) L.Limit
  have : TopologicalSpace.MetrizableSpace L.Limit := Manifold.metrizableSpace (𝓡 4) L.Limit
  have : LocallyCompactSpace L.Limit := Manifold.locallyCompact_of_finiteDimensional (𝓡 4)
  have := riemannianVolumeMeasure_isLocallyFiniteMeasure (I := 𝓡 4) (M := L.Limit) L.metric
  have hcont : Continuous fun x => (4 * Real.pi * L.age)⁻¹ ^ 2 * Real.exp (-L.potential x) :=
    continuous_const.mul (Real.continuous_exp.comp L.potential_smooth.continuous.neg)
  have : IsLocallyFiniteMeasure L.gaussianMeasure :=
    IsLocallyFiniteMeasure.withDensity_ofReal hcont
  have : L.gaussianMeasure.Regular := inferInstance
  refine measure_univ_le_of_tendsto_compact_tests _ _ 1 (fun i => ?_) L.tests
  have hP := (X (L.subsequence i)).isKernel.isProbabilityMeasure_conjugate
    (hslice (L.subsequence i)).1 (hslice (L.subsequence i)).2 le_rfl
    (X (L.subsequence i)).data.basepoint
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    (L.chart_embedding i).comap_apply]
  exact prob_le_one

end SplitStaticLimit

namespace SplitConeLimit
variable {k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The Gaussian cone measure of the cone layer has mass at most one on `{r > 0}`. -/
theorem coneMass_le_one (C : SplitConeLimit k m X y t)
    (hslice : ∀ i, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time) :
    letI : MeasurableSpace C.Link := borel C.Link
    (((riemannianVolumeMeasure (𝓡 m) C.Link C.linkMetric).prod
        (volume.prod volume)).withDensity
          (fun p => ENNReal.ofReal (splitConeDensity m k C.entropy C.age p.2.1 p.2.2))).restrict
            {p | 0 < p.2.1} univ ≤ 1 := by
  let : MeasurableSpace C.Link := borel C.Link
  have : BorelSpace C.Link := ⟨rfl⟩
  let : MeasurableSpace C.Limit := borel C.Limit
  have : BorelSpace C.Limit := ⟨rfl⟩
  have hpos : MeasurableSet {p : C.Link × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have hae : AEMeasurable C.cone ((((riemannianVolumeMeasure (𝓡 m) C.Link
      C.linkMetric).prod (volume.prod volume)).withDensity
        (fun p => ENNReal.ofReal (splitConeDensity m k C.entropy C.age p.2.1 p.2.2))).restrict
          {p | 0 < p.2.1}) :=
    C.cone_continuousOn.aemeasurable hpos
  have h := congrArg (fun m : Measure C.Limit => m univ) C.cone_measure
  simp only [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, preimage_univ] at h
  rw [h]
  exact (Measure.restrict_apply_le _ _).trans
    (C.toSplitStaticLimit.gaussianMeasure_univ_le_one hslice |>.trans' le_rfl)

end SplitConeLimit

end RicciFlow.Bamler.Structure

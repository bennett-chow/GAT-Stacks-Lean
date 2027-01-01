/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NativeRoundGaussian
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CountableRoundDefects

/-! # Recovery of the prescribed normalized round slice law -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry MeasureTheory Bamler
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint
open SphericalEnd PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ

/-- The Borel pushforward agrees with pushforward into any compatible measurable space. -/
theorem nativeBorelMeasure_map {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure X) (f : X → Y) (hf : Measurable f) :
    nativeBorelMeasure (@Measure.map X Y _ (borel Y) f ν) = Measure.map f ν := by
  have hf' : @Measurable X Y _ (borel Y) f := by rwa [← BorelSpace.measurable_eq (α := Y)]
  ext A hA
  have hA' : @MeasurableSet Y (borel Y) A := by rwa [← BorelSpace.measurable_eq (α := Y)]
  rw [nativeBorelMeasure_apply,Measure.map_apply hf' hA',Measure.map_apply hf hA]

/-- At almost every negative time with countably many actual radius defects, the
prescribed spherical factor and centered Gaussian are recovered by one isometric
choice of round coordinates. -/
theorem EntropyFlatTangent.ae_round_slice_native_law_of_countable_defects
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {p : (P).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
    (hfull : D.HasFullKernelMeasure) :
    ∀ᵐ t : ℝ, ∀ (ht : t < 0) (θ : (P).flow.Slice ⟨t,ht.le⟩ ≃ RoundCylinder),
      (∀ x y, edist x y = cylinderSliceEDist ⟨t,ht⟩ (θ x) (θ y)) →
      (⋃ j, D.roundChartImage ht θ j)ᶜ.Countable →
      ∃ χ : (P).flow.Slice ⟨t,ht.le⟩ ≃ᵐ RoundCylinder,
        (∀ x y, edist x y = cylinderSliceEDist ⟨t,ht⟩ (χ x) (χ y)) ∧
        Measure.map χ ((P).conjugate.probability ⟨t,ht.le⟩).toMeasure = cylinderConjugate t := by
  filter_upwards [E.ae_round_gaussian_of_countable_defects B D hfull] with t h
  intro ht θ hθ hc
  obtain ⟨a,ha⟩ := h ht θ hθ hc
  let q := (P).conjugate.probability ⟨t,ht.le⟩
  have hθo := round_slice_isOpenEmbedding ⟨t,ht⟩ θ hθ
  have hθc := hθo.continuous
  have hθm := hθc.measurable
  have hμ := congrArg (fun ν => nativeBorelMeasure (X := RoundCylinder) ν) ha
  rw [nativeBorelMeasure_map _ _ hθm,nativeBorelMeasure_withDensity] at hμ
  let : IsProbabilityMeasure (Measure.map θ q.toMeasure) :=
    (Measure.isProbabilityMeasure_map_iff hθm.aemeasurable).mpr inferInstance
  have hmap := map_roundCenterTranslation_of_gaussian_volume ⟨t,ht⟩
    (roundDensityCeiling E.entropy t) a (Measure.map θ q.toMeasure) hμ
  let χ := θ.trans (roundCenterTranslation a)
  have hχ : Continuous χ := (continuous_roundCenterTranslation a).comp hθc
  have hi : Continuous χ.symm := by
    have hiθ : Continuous θ.symm :=
      (θ.toHomeomorphOfContinuousOpen hθc hθo.isOpenMap).symm.continuous
    exact hiθ.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  let ξ : (P).flow.Slice ⟨t,ht.le⟩ ≃ᵐ RoundCylinder := ⟨χ,hχ.measurable,hi.measurable⟩
  refine ⟨ξ,fun x y => (hθ x y).trans (roundCenterTranslation_edist ⟨t,ht⟩ a _ _).symm,?_⟩
  rw [Measure.map_map (continuous_roundCenterTranslation a).measurable hθm] at hmap
  exact hmap

end BryantBlueprint

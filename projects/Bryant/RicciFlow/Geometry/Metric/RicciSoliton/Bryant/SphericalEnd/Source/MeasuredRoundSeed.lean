/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundAtlasMeasure

/-! # Measured data recovered from an actual round metric seed -/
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
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- The isometric coordinates in the supported representative exist at almost every
negative time of the original metric seed. -/
theorem ae_round_coordinates_of_seed {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry (P)) :
    ∀ᵐ t : ℝ, ∀ ht : t < 0, ∃ θ : (P).flow.Slice ⟨t,ht.le⟩ ≃ RoundCylinder,
      ∀ x y, edist x y = cylinderSliceEDist ⟨t,ht⟩ (θ x) (θ y) := by
  have hall : ∀ᵐ t : ℝ, t ∈ Q.times → t ∈ e.times := by
    rw [ae_iff]
    exact measure_mono_null (fun _ h => by simpa using h) e.null_left
  filter_upwards [hall] with t h
  intro ht
  obtain ⟨htQ,k,hk⟩ := hQ ⟨t,ht⟩
  let j : Q.flow.Slice ⟨t,htQ⟩ ≃ᵢ (P).flow.Slice ⟨t,ht.le⟩ := e.iso.slice ⟨t,h htQ⟩
  exact ⟨j.symm.toEquiv.trans k,fun x y => (j.symm.isometry x y).symm.trans (hk _ _)⟩

/-- At almost every time there exist actual round coordinates, an open chart domain
of full distinguished mass, and a single locally constant Gaussian center on that
domain. The equality of measures is on the entire geometric cylinder. -/
theorem EntropyFlatTangent.ae_exists_measured_round_seed
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {p : (P).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
    (hfull : D.HasFullKernelMeasure) {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry (P)) :
    ∀ᵐ t : ℝ, ∀ ht : t < 0, ∃ θ : (P).flow.Slice ⟨t,ht.le⟩ ≃ RoundCylinder,
      (∀ x y, edist x y = cylinderSliceEDist ⟨t,ht⟩ (θ x) (θ y)) ∧
      let U := ⋃ j, D.roundChartImage ht θ j
      let m := @Measure.map _ RoundCylinder _ (borel RoundCylinder) θ
        ((P).conjugate.probability ⟨t,ht.le⟩).toMeasure
      let V := riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t,ht⟩)
      let v := densityInRoundCoordinates ht θ
      IsOpen U ∧ (∀ᵐ y ∂m, y ∈ U) ∧ m = (V.restrict U).withDensity (ENNReal.ofReal ∘ v) ∧
        ∃ a : U → ℝ, IsLocallyConstant a ∧ ∀ y : U,
          HasAxialGaussianGerm v (roundDensityCeiling E.entropy t) (-t) y (a y) := by
  filter_upwards [ae_round_coordinates_of_seed hQ e, E.ae_round_atlas_gaussian_density B D hfull,
    E.ae_round_slice_measure_eq B D hfull] with t hcoord hgaussian hμ
  intro ht
  obtain ⟨θ,hθ⟩ := hcoord ht
  obtain ⟨hU,hcover,hcenter⟩ := hgaussian ht θ hθ
  exact ⟨θ,hθ,hU,hcover,hμ ht θ hθ,hcenter⟩

/-- A connected chart domain of full *geometric volume* suffices to obtain the
single Gaussian on the complete cylinder, including the exceptional set. -/
theorem EntropyFlatTangent.ae_round_gaussian_of_connected_full_volume
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {p : (P).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
    (hfull : D.HasFullKernelMeasure) :
    ∀ᵐ t : ℝ, ∀ (ht : t < 0) (θ : (P).flow.Slice ⟨t, ht.le⟩ ≃ RoundCylinder),
      (∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (θ x) (θ y)) →
      let U := ⋃ j, D.roundChartImage ht θ j
      let V := riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t,ht⟩)
      IsPreconnected U → (∀ᵐ y ∂V, y ∈ U) → ∃ a : ℝ,
        @Measure.map _ RoundCylinder _ (borel RoundCylinder) θ
          ((P).conjugate.probability ⟨t,ht.le⟩).toMeasure =
        V.withDensity (fun y => ENNReal.ofReal (roundDensityCeiling E.entropy t *
          Real.exp (-((y.2-a)^2/(4*(-t)))))) := by
  filter_upwards [E.ae_round_atlas_gaussian_density B D hfull,E.ae_round_slice_measure_eq B D hfull]
    with t hg hm
  intro ht θ hθ
  let U := ⋃ j, D.roundChartImage ht θ j
  let V := riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t,ht⟩)
  dsimp only
  intro hconn hvol
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn
  obtain ⟨_,_,b,hb,hgerm⟩ := hg ht θ hθ
  obtain ⟨a,ha⟩ := hb.exists_eq_const
  refine ⟨a,?_⟩
  apply (hm ht θ hθ).trans
  rw [Measure.restrict_eq_self_of_ae_mem hvol]
  apply withDensity_congr_ae
  filter_upwards [hvol] with y hy
  have hv := (hgerm ⟨y,hy⟩).self_of_nhds
  rw [ha] at hv
  exact congrArg ENNReal.ofReal hv

end BryantBlueprint

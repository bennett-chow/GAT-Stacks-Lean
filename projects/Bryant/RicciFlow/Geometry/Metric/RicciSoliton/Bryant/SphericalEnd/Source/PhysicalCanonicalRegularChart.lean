/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCanonicalChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartForwardHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartConjugateHeat
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.RegularPart

/-! # The physical canonical Ricci flow is a global Bamler regular chart -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))

/-- The gradient-generated gauge on the entire smooth steady model satisfies all the
fields of Bamler’s regular-chart definition on the full negative-time restriction. -/
def restrictedPhysicalCanonicalRegularChart : (P.flow.restrict hdom).RegularChart := by
  let : ConnectedSpace M := H.connected
  exact {
    dim := 4
    Carrier := M
    times := Iio 0
    ordConnected_times := ordConnected_Iio
    times_subset := Subset.rfl
    metric := canonicalMetricFamily g (-f) 0 H.complete H.steady
    isRicciFlowOn := isRicciFlowOn_steady_canonical g f H.complete H.steady
    slice := fun t x => e t (canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady t x)
    isOpenEmbedding := (H.physicalCanonicalCoordinates hB hdom e he).isOpenEmbedding
    localIsometry := fun t _ => ⟨univ,univ_mem,fun a _ b _ =>
      H.physicalCanonicalCoordinates_edist hdom e he t a b⟩
    heat := H.canonical_heat_of_bounded_heatFlow e he
    conjugate := H.canonical_density_of_conjugateHeatFlow e he }

/-- The global physical chart on the actual blow-up pair, with canonical time slices. -/
def physicalCanonicalRegularChart : P.flow.RegularChart :=
  (H.restrictedPhysicalCanonicalRegularChart hB hdom e he).liftTimeRestrictionOfLeftAccumulation
    (isOpen_Iio.preimage continuous_subtype_val)
    (fun t => MetricFlow.isLeftAccumulationTime_of_isOpen isOpen_Iio t.property)

include H hB he in
/-- Every point of the measured smooth steady source has a genuine four-dimensional
regular chart in the canonical gauge. -/
theorem hasLocalDimension_four (z : P.flow.SpaceTime) : P.flow.HasLocalDimension z 4 := by
  let := H.connected
  let c := H.physicalCanonicalRegularChart hB hdom e he
  have hneg := P.subset z.time.property
  let t : Iio (0 : ℝ) := ⟨z.time,hneg⟩
  refine ⟨c,rfl,mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hneg),?_⟩
  let Φ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady t
  refine ⟨⟨Φ.symm ((e t).symm z.point),t⟩,?_⟩
  change (⟨z.time,e t (Φ (Φ.symm ((e t).symm z.point)))⟩ : P.flow.SpaceTime) = z
  apply congrArg (fun y : P.flow.Slice z.time => (⟨z.time,y⟩ : P.flow.SpaceTime))
  exact (congrArg (e t) (Φ.apply_symm_apply _)).trans ((e t).apply_symm_apply z.point)

include H hB he in
/-- The regular part of the original smooth measured steady source is the whole spacetime. -/
theorem physical_regularPart_eq_univ : P.flow.regularPart = univ :=
  eq_univ_of_forall fun z => MetricFlow.isRegularPoint_iff_exists_hasLocalDimension.mpr
    ⟨4,H.hasLocalDimension_four hB hdom e he z⟩

end BryantBlueprint.SmoothCylindricalModel

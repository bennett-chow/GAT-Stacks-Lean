/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Directional
import RicciFlow.Analysis.Sobolev.ScalarChartPartial
import RicciFlow.Geometry.Manifold.CompactChartFrame

/-! # Actual directional and chart derivatives: contract -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff Topology InnerProductSpace NNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The selected intrinsic derivative is exactly the native Euclidean chart partial. -/
def scalarChartDirectionalContract (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (V : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (i : Fin (Module.finrank ℝ E)) : Prop :=
  let D := (scalar_h1_directional g V).2.choose
  let P := scalarChartPartial g α hO hOc hOs i
  let R := chartRestrictionLp g α hO.measurableSet hOc hOs 2
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  R.comp D = P ∧
    ∀ u, P u =ᵐ[volume.restrict O] fun y =>
      g.inner (κ y) (scalarGlobalGradient g u (κ y)) (V.val (κ y))

open private raw_partial_eq from RicciFlow.Analysis.Sobolev.ScalarChartPartial

/-- The exact bounded intrinsic derivative is the chart partial of the same native H1 scalar. -/
theorem scalar_h1_directional_chart (g : SmoothRiemannianMetric I M) (α : M)
    (O : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (V : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (i : Fin (Module.finrank ℝ E))
    (hV : ∀ y ∈ O, V.val ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      chartBasisVecFiber (I := I) α i
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) :
    scalarChartDirectionalContract g α hO hOc hOs V i := by
  unfold scalarChartDirectionalContract
  intro D P R κ
  have he : R.comp D = P := by
    apply scalarChartPartial_unique g α hO hOc hOs i
    intro S
    apply Lp.ext
    have hd := (scalar_h1_directional g V).2.choose_spec.1.2.2 S
    filter_upwards [chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2
      (D (smoothToTensorH1Compl g 0 0 S)),
      ae_chartInverse_of_ae g α hO.measurableSet hOc hOs hd,
      scalarChartPartialCore_coeFn g α hO hOc hOs i S,
      ae_restrict_mem hO.measurableSet] with y hr hd hp hy
    change R (D (smoothToTensorH1Compl g 0 0 S)) y = _
    rw [hr, hd, hV y hy, hp, raw_partial_eq g α
      (TensorRSField.scalar0_smooth S.toCcTensor.toSection) i (hOs (subset_closure hy))]
    simp only [mvfderiv_real_eq_mfderiv, inner_gradFun]
    rfl
  refine ⟨he, ?_⟩
  intro u
  have hev : R (D u) = P u := congrArg (fun L : TensorH1Compl g 0 0 →L[ℝ]
    Lp ℝ 2 (volume.restrict O) => L u) he
  rw [← hev]
  exact (chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2 (D u)).trans
    (ae_chartInverse_of_ae g α hO.measurableSet hOc hOs
      ((scalar_h1_directional g V).2.choose_spec.1.1 u))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end

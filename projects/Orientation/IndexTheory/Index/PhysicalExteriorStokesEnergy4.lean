import IndexTheory.Index.PhysicalExteriorEnergyIntegral4
import IndexTheory.Index.PhysicalExteriorFluxDivergence4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalExteriorStokesEnergy4
open PhysicalExteriorEnergyIntegral4 PhysicalExteriorFluxDivergence4 PhysicalExteriorFlux4
open MetricComplexCotangent
open ActualPhysicalExteriorExactEnergy4 PhysicalHodgeStarL2
open PhysicalExteriorWedgeEnergy4 ActualExteriorSquarePrimitive4
open MetricComplexTwoForm4 MetricTwoFormRange4
open DifferentialGeometry Bundle Set Filter
open Spin4 Spin4.WeakLocalization4 Spin4.VariationWeitzenbock4 SmoothDPlus4 FullExteriorFrame4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [I.Boundaryless]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

open MeasureTheory HermitianSectionL2 DifferentialGeometry.Integral.Measure
variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
private local instance outputRealNS : NormedSpace ℝ
    (L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _

include hm hq Q in
/-- Actual global integral vanishing, obtained from the constructed smooth
flux and the pinned compact Riemannian divergence theorem. -/
theorem integral_actual_primitive_eq_zero
    (α : SmoothRealOneForm (I := I) (M := M)) :
    (∫ x, (DifferentialForm.exteriorDerivative (exactExteriorPrimitive α) x)
      (fun i => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single i 1)) ∂riemannianVolumeMeasure I M g) = 0 := by
  calc
    _ = ∫ x, DifferentialGeometry.Integral.DivergenceTheorem.divergenceG g
          (fluxSection C g q hm hq Q α) x ∂riemannianVolumeMeasure I M g := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (actual_primitive_divergence C g q hm hq Q α)
    _ = 0 := integral_divergence_flux_eq_zero C g q hm hq Q α

include Q in
/-- The genuine physical exterior Hodge-star energy vanishes for every
actual smooth real one-form, with the original Riemannian volume. -/
theorem physical_L2_star_energy_zero
    (α : SmoothRealOneForm (I := I) (M := M)) :
    (inner ℂ
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq α))
      (starL2 C (riemannianVolumeMeasure I M g)
        (smoothEmbedding I (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq α)))).re = 0 := by
  rw [physical_L2_star_energy_eq_integral_primitive C g q hm hq α]
  exact integral_actual_primitive_eq_zero C g q hm hq Q α
end IndexTheory.Index.PhysicalExteriorStokesEnergy4
#print axioms IndexTheory.Index.PhysicalExteriorStokesEnergy4.physical_L2_star_energy_zero
#lint- only unusedArguments simpNF synTaut

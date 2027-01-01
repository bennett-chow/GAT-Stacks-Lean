import IndexTheory.Index.ActualPhysicalExteriorExactEnergy4
import IndexTheory.Index.PhysicalHodgeStarL2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalExteriorEnergyIntegral4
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
  [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))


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

include hm hq in
/-- Integrability of the actual primitive-derivative coefficient follows
from the smooth physical Hermitian pairing, not from a zero-integral convention. -/
theorem integrable_actual_primitive_energy
    (α : SmoothRealOneForm (I := I) (M := M)) :
    Integrable (fun x => (DifferentialForm.exteriorDerivative (exactExteriorPrimitive α) x)
      (fun i => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single i 1))) (riemannianVolumeMeasure I M g) := by
  have hi := (integrable_inner I (riemannianVolumeMeasure I M g)
    (fullExterior C g q hm hq α) (starSection C (fullExterior C g q hm hq α))).re
  exact hi.congr (Filter.Eventually.of_forall (fun x =>
    physical_star_energy_eq_exact_primitive C g q hm hq α x))

/-- The actual physical L2 Hodge-star pairing is the physical integral of the
actual primitive derivative. This equality asserts no integral vanishing. -/
theorem physical_L2_star_energy_eq_integral_primitive
    (α : SmoothRealOneForm (I := I) (M := M)) :
    (inner ℂ
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq α))
      (starL2 C (riemannianVolumeMeasure I M g)
        (smoothEmbedding I (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq α)))).re =
      ∫ x, (DifferentialForm.exteriorDerivative (exactExteriorPrimitive α) x)
        (fun i => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single i 1)) ∂riemannianVolumeMeasure I M g := by
  rw [starL2_smooth C (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq α),
    (smoothEmbedding I (riemannianVolumeMeasure I M g)).inner_map_map]
  change RCLike.re (innerIntegral I (riemannianVolumeMeasure I M g)
    (fullExterior C g q hm hq α) (starSection C (fullExterior C g q hm hq α))) = _
  unfold innerIntegral
  rw [← integral_re (integrable_inner I (riemannianVolumeMeasure I M g)
    (fullExterior C g q hm hq α) (starSection C (fullExterior C g q hm hq α)))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => physical_star_energy_eq_exact_primitive C g q hm hq α x)
end IndexTheory.Index.PhysicalExteriorEnergyIntegral4
#print axioms IndexTheory.Index.PhysicalExteriorEnergyIntegral4.physical_L2_star_energy_eq_integral_primitive
#lint- only unusedArguments simpNF synTaut

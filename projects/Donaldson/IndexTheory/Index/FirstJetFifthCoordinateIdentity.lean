import IndexTheory.Index.FifthJetCoordinates
import IndexTheory.Index.FirstJetLift

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.FifthJetLiftIdentity

open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH3 HermitianSectionH4 HermitianSectionH5
open HermitianScalarMultiplier ChartTestReconstruction LocalizedReconstruction
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
/-- Exact ordered fifth-jet recovery from the actual first-jet lift. -/
theorem firstJetLift_fourthDerivativeL2 (g : SmoothRiemannianMetric I M) (a b : M) {χ η : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (v w z t r : EuStd) :
    fourthDerivativeL2Linear I a b hη hηa hηb w z t r
      (toSection I _ (FirstJetLift.firstJetLift I g a b hχ ha hb s v)) =
        fifthDerivativeL2Linear I a b hχ ha hb v w z t r (toSection I _ s) := by
  apply Lp.ext
  filter_upwards [(fourthDerivativeCoordinates_memLp I a b hη hηa hηb
      (toSection I _ (FirstJetLift.firstJetLift I g a b hχ ha hb s v)) w z t r).coeFn_toLp,
    (fifthDerivativeCoordinates_memLp I a b hχ ha hb (toSection I _ s) v w z t r).coeFn_toLp] with y hy hz
  simp only [fourthDerivativeL2Linear, fifthDerivativeL2Linear,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [hy, hz]
  change fderiv ℝ (fun x => fderiv ℝ
      (fun x => fderiv ℝ (fun x => fderiv ℝ
        (chartCoordinatesLinear I a b η
          (toSection I _ (FirstJetLift.firstJetLift I g a b hχ ha hb s v))) x w) x z) x t) y r = _
  rw [FirstJetLift.firstJetLift_coordinates I g a b hχ ha hb s v η hηone]
  rfl


end IndexTheory.Index.FifthJetLiftIdentity

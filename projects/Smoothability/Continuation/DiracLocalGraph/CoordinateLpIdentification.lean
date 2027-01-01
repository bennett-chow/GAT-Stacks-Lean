import Continuation.SpinCCompatibility.Donor.HermitianSectionH1
import Continuation.DiracSupportedGraph.ScalarMultiplier
import Continuation.SpinCCompatibility.Donor.HermitianSectionChartL2
import Continuation.SpinCCompatibility.Donor.SectionL2Norm
import Continuation.SpinCCompatibility.Analysis.ReverseChartNorm
import Continuation.SpinCCompatibility.Donor.SpinorL2Space4

/-! Original smooth chart value and derivative classes from exact coordinate identities. -/
noncomputable section
namespace IndexTheory.Index.CoordinateLpIdentification
open Bundle Filter Function MeasureTheory Set
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open HermitianSectionChartReconstruction HermitianScalarMultiplier
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
open scoped IndexTheory.Index.ComplexSmoothSections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  Spin4.volumeOpenPositive g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open HermitianSectionH1

omit [SecondCountableTopology F] [∀ (x : M), IsScalarTower ℝ ℂ (V x)]
  [UnitaryAtlas F V] in
/-- A literal global coordinate identity identifies the original smooth chart L2 class. -/
theorem smoothChartL2_eq_toLp_of_coordinates
    (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (ψ : EuStd → F) (hψ : MemLp ψ 2 volume)
    (he : chartCoordinatesLinear I a b η (toSection I _ s) = ψ) :
    smoothChartL2 I g a b hη hηa hηb s = hψ.toLp ψ := by
  apply Lp.ext
  filter_upwards [(chartCoordinates_memLp I a b hη hηa hηb (toSection I _ s)).coeFn_toLp,
    hψ.coeFn_toLp] with y hy hz
  exact hy.trans ((congrFun he y).trans hz.symm)

omit [SecondCountableTopology F] [∀ (x : M), IsScalarTower ℝ ℂ (V x)]
  [UnitaryAtlas F V] in
/-- Differentiating the same coordinate identity identifies the original first-partial class. -/
theorem derivativeL2_eq_toLp_of_coordinates
    (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (ψ : EuStd → F) (v : EuStd)
    (hψ : MemLp (fun y => fderiv ℝ ψ y v) 2 volume)
    (he : chartCoordinatesLinear I a b η (toSection I _ s) = ψ) :
    derivativeL2Linear I a b hη hηa hηb v (toSection I _ s) =
      hψ.toLp (fun y => fderiv ℝ ψ y v) := by
  apply Lp.ext
  filter_upwards [(chartCoordinates_fderiv_memLp I a b hη hηa hηb
    (toSection I _ s) v).coeFn_toLp, hψ.coeFn_toLp] with y hy hz
  exact hy.trans ((congrArg (fun f => fderiv ℝ f y v) he).trans hz.symm)

end IndexTheory.Index.CoordinateLpIdentification

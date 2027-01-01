import Continuation.DiracSupportedGraph.ScalarMultiplierIdentities
import Continuation.DiracSupportedGraph.ScalarMultiplier
import Continuation.SpinCCompatibility.Donor.HermitianSectionChartL2
import Continuation.SpinCCompatibility.Donor.SectionL2Norm
import Continuation.SpinCCompatibility.Analysis.ReverseChartNorm
import Continuation.SpinCCompatibility.Donor.SpinorL2Space4

/-! Exact chart identities for nested original scalar cutoffs. -/
noncomputable section
namespace IndexTheory.Index.LocalizedReconstruction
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

omit [I.Boundaryless] [SecondCountableTopology F]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V] in
/-- An outer chart cutoff equal to one on the inner support retains the exact inner chart value. -/
theorem chartCoordinatesLinear_smoothMultiplier
    (g : SmoothRiemannianMetric I M) (a b : M) {χ η : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    chartCoordinatesLinear I a b η
      (toSection I _ (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) =
        chartCoordinatesLinear I a b χ (toSection I _ s) := by
  change pushed I a _ = pushed I a _
  apply congrArg (pushed I a)
  funext x
  change η x • (trivializationAt F V b).linearMapAt ℂ x (χ x • toSection I _ s x) =
    χ x • (trivializationAt F V b).linearMapAt ℂ x (toSection I _ s x)
  by_cases hx : χ x = 0
  · simp only [hx, zero_smul, map_zero, smul_zero]
  · rw [he x (subset_tsupport χ hx), one_smul]
    exact LinearMap.map_smul_of_tower ((trivializationAt F V b).linearMapAt ℂ x) (χ x) _

omit [SecondCountableTopology F] [UnitaryAtlas F V] in
/-- The original smooth chart L2 classes satisfy the same nested-cutoff identity exactly. -/
theorem smoothChartL2_smoothMultiplier
    (g : SmoothRiemannianMetric I M) (a b : M) {χ η : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hχa : tsupport χ ⊆ (chartAt H a).source)
    (hχb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    smoothChartL2 I g a b hη hηa hηb
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s) =
        smoothChartL2 I g a b hχ hχa hχb s := by
  apply Lp.ext
  have heq := chartCoordinatesLinear_smoothMultiplier I g a b hχ he s
  filter_upwards [(chartCoordinates_memLp I a b hη hηa hηb
    (toSection I _ (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s))).coeFn_toLp,
    (chartCoordinates_memLp I a b hχ hχa hχb (toSection I _ s)).coeFn_toLp] with y hy hz
  exact hy.trans ((congrFun heq y).trans hz.symm)

end IndexTheory.Index.LocalizedReconstruction

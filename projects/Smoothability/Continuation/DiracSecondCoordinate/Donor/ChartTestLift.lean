import Continuation.DiracSecondCoordinate.Donor.SmoothCoordinates
import Continuation.SpinCCompatibility.Donor.SpinorL2Space4
import Continuation.DiracSecondCoordinate.Donor.ModelBundleTest
import Continuation.SpinCCompatibility.Donor.HermitianSectionChartL2

/-! Selected literal chart-derivative producers; no higher Sobolev carrier assumed. -/
noncomputable section
namespace IndexTheory.Index.ChartTestReconstruction
open Bundle Filter Function MeasureTheory Set
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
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
  Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  Spin4.volumeOpenPositive g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open Spin4.WeakChartTranspose4
open DifferentialGeometry.Analysis.Sobolev.Chart

/-- The existing bundle test viewed on the original smooth L2 carrier. -/
def liftTest (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → F)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet) :
    SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  bundleTest a b ψ hψ hψc hψt hψb

omit [I.Boundaryless] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem liftTest_coordinates (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → F)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet) (x : M) :
    coordinates I (riemannianVolumeMeasure I M g) b
      (liftTest I g a b ψ hψ hψc hψt hψb) x = modelTestPullback (I := I) a ψ x := by
  by_cases hx : x ∈ (trivializationAt F V b).baseSet
  · rw [coordinates, (trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hx]
    exact bundleTest_coordinates a b ψ hψ hψc hψt hψb hx
  · have hz : modelTestPullback (I := I) a ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun hs => hx (hψb (modelTestPullback_tsupport a hψc hψt hs)))
    change (trivializationAt F V b).linearMapAt ℂ x
      ((trivializationAt F V b).symmL ℝ x (modelTestPullback (I := I) a ψ x)) = _
    rw [hz, map_zero, map_zero]

omit [I.Boundaryless] [SecondCountableTopology F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
/-- The actual chart map recovers the input at every point, with the genuine
model-to-Euclidean equivalence explicitly retained. -/
theorem chartCoordinates_liftTest (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → F)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet)
    (η : M → ℝ) (hηone : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    chartCoordinatesLinear I a b η
      (toSection I _ (liftTest I g a b ψ hψ hψc hψt hψb)) = ψ ∘ toEuclidean.symm := by
  funext y
  change pushed I a (fun x => η x • coordinates I (riemannianVolumeMeasure I M g) b
    (liftTest I g a b ψ hψ hψc hψt hψb) x) y = ψ (toEuclidean.symm y)
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hy, liftTest_coordinates]
    have hz : toEuclidean.symm y ∈ (extChartAt I a).target := by
      obtain ⟨z,hz,rfl⟩ := hy
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    rw [modelTestPullback_inverseChart a hz]
    by_cases hs : ψ (toEuclidean.symm y) = 0
    · simp only [hs, smul_zero]
    · rw [hηone _ ⟨_,subset_tsupport ψ hs,rfl⟩,one_smul]
  · rw [pushed_apply_of_notMem I a _ hy]
    symm
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    apply hy
    exact ⟨toEuclidean.symm y,hψt hz,ContinuousLinearEquiv.apply_symm_apply _ _⟩

end IndexTheory.Index.ChartTestReconstruction

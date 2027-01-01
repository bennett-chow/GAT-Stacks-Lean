import Continuation.SpinCCompatibility.Donor.HermitianSectionL2
import Continuation.SpinCCompatibility.Donor.SpinCBundleCore4
import Continuation.SpinCCompatibility.VolumeCompatibility

/-!
# Actual complex spinor L2 spaces for the Riemannian measure

The genuine cocycle bundles have unitary actual trivializations. The pinned
PC/GC Riemannian volume is finite on the compact manifold and positive on
nonempty open sets. Consequently the generic integrated section construction
applies to these SAME positive and negative spinor bundles.
-/

noncomputable section
namespace IndexTheory.Index.Spin4
open Bundle MeasureTheory
open HermitianSectionL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

instance positiveUnitaryAtlas : UnitaryAtlas positiveSpinors C.positiveCore.Fiber where
  inner_trivializationAt x₀ x _ v w :=
    C.positiveLocalTriv_inner (C.indexAt x₀) x v w

instance negativeUnitaryAtlas : UnitaryAtlas negativeSpinors C.negativeCore.Fiber where
  inner_trivializationAt x₀ x _ v w :=
    C.negativeLocalTriv_inner (C.indexAt x₀) x v w

variable [Module.Finite ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance Donor_SpinorL2Space4_local_1
    : MeasurableSpace M := borel M
private local instance Donor_SpinorL2Space4_local_2
    : BorelSpace M := ⟨rfl⟩

instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [Smoothability.SpinSpinCCompatibility.donorVolume_eq_accepted g]
  infer_instance

instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [Smoothability.SpinSpinCCompatibility.donorVolume_eq_accepted g]
  infer_instance

/-- Actual positive spinor smooth sections with the Riemannian L2 norm. -/
abbrev PositiveSmoothL2 (g : SmoothRiemannianMetric I M) :=
  HermitianSectionL2.SmoothL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I
    (riemannianVolumeMeasure I M g)

/-- Actual negative spinor smooth sections with the same Riemannian L2 norm. -/
abbrev NegativeSmoothL2 (g : SmoothRiemannianMetric I M) :=
  HermitianSectionL2.SmoothL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I
    (riemannianVolumeMeasure I M g)

/-- The positive complex Hilbert completion uses the actual cocycle bundle. -/
abbrev PositiveL2Space (g : SmoothRiemannianMetric I M) :=
  HermitianSectionL2.L2Space (F := positiveSpinors) (V := C.positiveCore.Fiber) I
    (riemannianVolumeMeasure I M g)

/-- The negative complex Hilbert completion uses the same metric and cocycle. -/
abbrev NegativeL2Space (g : SmoothRiemannianMetric I M) :=
  HermitianSectionL2.L2Space (F := negativeSpinors) (V := C.negativeCore.Fiber) I
    (riemannianVolumeMeasure I M g)

/-- Faithful complex-linear isometric inclusion of actual positive sections. -/
def positiveSmoothEmbedding (g : SmoothRiemannianMetric I M) :
    PositiveSmoothL2 C g →ₗᵢ[ℂ] PositiveL2Space C g :=
  HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g)

/-- Faithful complex-linear isometric inclusion of actual negative sections. -/
def negativeSmoothEmbedding (g : SmoothRiemannianMetric I M) :
    NegativeSmoothL2 C g →ₗᵢ[ℂ] NegativeL2Space C g :=
  HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g)

theorem denseRange_positiveSmoothEmbedding (g : SmoothRiemannianMetric I M) :
    DenseRange (positiveSmoothEmbedding C g) :=
  HermitianSectionL2.denseRange_smoothEmbedding I (riemannianVolumeMeasure I M g)

theorem denseRange_negativeSmoothEmbedding (g : SmoothRiemannianMetric I M) :
    DenseRange (negativeSmoothEmbedding C g) :=
  HermitianSectionL2.denseRange_smoothEmbedding I (riemannianVolumeMeasure I M g)

end IndexTheory.Index.Spin4

end

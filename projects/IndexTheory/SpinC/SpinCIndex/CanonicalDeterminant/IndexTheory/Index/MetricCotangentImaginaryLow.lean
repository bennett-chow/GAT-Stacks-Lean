import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.FixedAntiFixed
import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.MetricCotangentConjugationScalar

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.MetricCotangentImaginaryLow
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open Spin4 MetricComplexCotangent MetricCotangentL2Real MetricCotangentH1Real
open MetricCotangentConjugationScalar FixedAntiFixed
open scoped Manifold ContDiff Topology

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual anti-fixed subspace of the original metric cotangent L2. -/
def imaginaryL2Subspace : Submodule ℝ Q.L2Space := antiFixedSubspace (conjugation Q)

theorem mem_imaginaryL2Subspace (u : Q.L2Space) :
    u ∈ imaginaryL2Subspace Q ↔ conjugation Q u = -u :=
  mem_antiFixedSubspace (conjugation Q) u

instance imaginaryL2CompleteSpace : CompleteSpace (imaginaryL2Subspace Q) :=
  FixedAntiFixed.antiFixedSubspace_complete (conjugation Q)

instance imaginaryL2InnerProductSpace : InnerProductSpace ℝ (imaginaryL2Subspace Q) := by
  letI : InnerProductSpace ℝ Q.L2Space := InnerProductSpace.rclikeToReal ℂ Q.L2Space
  exact Submodule.innerProductSpace (imaginaryL2Subspace Q)

/-- Multiplication by i on the EXISTING real L2, with unchanged inherited norm. -/
def realToImaginaryL2 : realSubspace Q ≃ₗᵢ[ℝ] imaginaryL2Subspace Q :=
  mulIEquiv (conjugation Q) (by intro u; simpa using conjugation_complex_smul Q Complex.I u)

theorem realToImaginaryL2_original (u : realSubspace Q) :
    (realToImaginaryL2 Q u).1 = Complex.I • u.1 := rfl

theorem imaginaryL2_inner (u v : imaginaryL2Subspace Q) :
    inner ℝ u v = (inner ℂ u.1 v.1).re := rfl

def imaginarySmoothL2 : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    imaginaryL2Subspace Q :=
  (realToImaginaryL2 Q).toLinearMap.comp (realSmoothEmbedding Q)

theorem imaginarySmoothL2_original
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    (imaginarySmoothL2 Q β).1 = HermitianSectionL2.smoothEmbedding
      (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)
      (Complex.I • Q.fromRealForm β) :=
  ((HermitianSectionL2.smoothEmbedding (F := C4) (V := Q.complexCore.Fiber)
    I (riemannianVolumeMeasure I M g)).map_smul Complex.I (Q.fromRealForm β)).symm

theorem imaginarySmoothL2_norm_sq
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    ‖imaginarySmoothL2 Q β‖ ^ 2 =
      ∫ x, β x (metricCovectorSharp g x (β x)) ∂riemannianVolumeMeasure I M g :=
  (congrArg (fun r : ℝ => r^2) ((realToImaginaryL2 Q).norm_map _)).trans
    (realSmoothEmbedding_norm_sq Q β)

theorem denseRange_imaginarySmoothL2 : DenseRange (imaginarySmoothL2 Q) :=
  (realToImaginaryL2 Q).surjective.denseRange.comp
    (denseRange_realSmoothEmbedding Q) (realToImaginaryL2 Q).continuous

theorem imaginarySmoothL2_injective : Function.Injective (imaginarySmoothL2 Q) :=
  (realToImaginaryL2 Q).injective.comp (realSmoothEmbedding_injective Q)

variable [I.Boundaryless]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)

private local instance : NormedSpace ℝ (ComplexH1 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexH1 Q ρ a b ha hb)

/-- The actual anti-fixed subspace of the literal original H1 graph. -/
def imaginaryH1Subspace : Submodule ℝ (ComplexH1 Q ρ a b ha hb) :=
  antiFixedSubspace (conjugationH1 Q ρ a b ha hb)

theorem mem_imaginaryH1Subspace (u : ComplexH1 Q ρ a b ha hb) :
    u ∈ imaginaryH1Subspace Q ρ a b ha hb ↔ conjugationH1 Q ρ a b ha hb u = -u :=
  mem_antiFixedSubspace (conjugationH1 Q ρ a b ha hb) u

instance imaginaryH1CompleteSpace : CompleteSpace (imaginaryH1Subspace Q ρ a b ha hb) :=
  FixedAntiFixed.antiFixedSubspace_complete (conjugationH1 Q ρ a b ha hb)

instance imaginaryH1InnerProductSpace : InnerProductSpace ℝ (imaginaryH1Subspace Q ρ a b ha hb) := by
  letI : InnerProductSpace ℝ (ComplexH1 Q ρ a b ha hb) :=
    InnerProductSpace.rclikeToReal ℂ (ComplexH1 Q ρ a b ha hb)
  exact Submodule.innerProductSpace (imaginaryH1Subspace Q ρ a b ha hb)

/-- Multiplication by i from the EXISTING fixed-real H1, with its original graph norm. -/
def realToImaginaryH1 : realH1Subspace Q ρ a b ha hb ≃ₗᵢ[ℝ] imaginaryH1Subspace Q ρ a b ha hb :=
  mulIEquiv (conjugationH1 Q ρ a b ha hb)
    (by intro u; simpa using conjugationH1_complex_smul Q ρ a b ha hb Complex.I u)

theorem realToImaginaryH1_original (u : realH1Subspace Q ρ a b ha hb) :
    (realToImaginaryH1 Q ρ a b ha hb u).1 = Complex.I • u.1 := rfl

theorem imaginaryH1_inner (u v : imaginaryH1Subspace Q ρ a b ha hb) :
    inner ℝ u v = (inner ℂ u.1 v.1).re := rfl

/-- Restriction of the literal original complex H1 inclusion, not a new lower map. -/
def imaginaryInclusion : imaginaryH1Subspace Q ρ a b ha hb →L[ℝ] imaginaryL2Subspace Q :=
  mapAntiFixed (conjugationH1 Q ρ a b ha hb) (conjugation Q)
    (HermitianSectionH1.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (fun u => (inclusion_conjugationH1 Q ρ a b ha hb u).symm)

theorem imaginaryInclusion_original (u : imaginaryH1Subspace Q ρ a b ha hb) :
    (imaginaryInclusion Q ρ a b ha hb u).1 =
      HermitianSectionH1.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem imaginaryInclusion_injective : Function.Injective (imaginaryInclusion Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact HermitianSectionH1.inclusion_injective (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb (congrArg Subtype.val h)

theorem imaginaryInclusion_norm_le (u : imaginaryH1Subspace Q ρ a b ha hb) :
    ‖imaginaryInclusion Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  HermitianSectionH1.inclusion_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

theorem imaginaryInclusion_mulI (u : realH1Subspace Q ρ a b ha hb) :
    imaginaryInclusion Q ρ a b ha hb (realToImaginaryH1 Q ρ a b ha hb u) =
      realToImaginaryL2 Q (realInclusion Q ρ a b ha hb u) := by
  apply Subtype.ext
  exact (HermitianSectionH1.inclusion (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb).map_smul Complex.I u.1

def imaginarySmoothH1 : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    imaginaryH1Subspace Q ρ a b ha hb :=
  (realToImaginaryH1 Q ρ a b ha hb).toLinearMap.comp (realSmoothH1 Q ρ a b ha hb)

theorem imaginarySmoothH1_original
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    (imaginarySmoothH1 Q ρ a b ha hb β).1 =
      HermitianSectionH1.smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a b ha hb (Complex.I • Q.fromRealForm β) :=
  ((HermitianSectionH1.smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb).map_smul Complex.I (Q.fromRealForm β)).symm

theorem imaginarySmoothH1_norm
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    ‖imaginarySmoothH1 Q ρ a b ha hb β‖ = ‖realSmoothH1 Q ρ a b ha hb β‖ :=
  (realToImaginaryH1 Q ρ a b ha hb).norm_map _

theorem imaginaryInclusion_smooth
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    imaginaryInclusion Q ρ a b ha hb (imaginarySmoothH1 Q ρ a b ha hb β) =
      imaginarySmoothL2 Q β :=
  imaginaryInclusion_mulI Q ρ a b ha hb (realSmoothH1 Q ρ a b ha hb β)

theorem denseRange_imaginarySmoothH1 : DenseRange (imaginarySmoothH1 Q ρ a b ha hb) :=
  (realToImaginaryH1 Q ρ a b ha hb).surjective.denseRange.comp
    (denseRange_realSmoothH1 Q ρ a b ha hb) (realToImaginaryH1 Q ρ a b ha hb).continuous

theorem imaginarySmoothH1_injective : Function.Injective (imaginarySmoothH1 Q ρ a b ha hb) :=
  (realToImaginaryH1 Q ρ a b ha hb).injective.comp (realSmoothH1_injective Q ρ a b ha hb)

end IndexTheory.Index.MetricCotangentImaginaryLow

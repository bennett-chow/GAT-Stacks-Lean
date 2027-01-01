import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.MetricCotangentImaginaryLow
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricCotangentImaginaryH2
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open Spin4 MetricComplexCotangent MetricCotangentL2Real
open MetricCotangentConjugationScalar FixedAntiFixed
open scoped Manifold ContDiff Topology

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open MetricCotangentH2Real
open MetricCotangentImaginaryLow
variable [I.Boundaryless]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)

private local instance : NormedSpace ℝ (ComplexH2 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexH2 Q ρ a b ha hb)

/-- The actual anti-fixed subspace of the literal original H2 graph. -/
def imaginaryH2Subspace : Submodule ℝ (ComplexH2 Q ρ a b ha hb) :=
  antiFixedSubspace (conjugationH2 Q ρ a b ha hb)

theorem mem_imaginaryH2Subspace (u : ComplexH2 Q ρ a b ha hb) :
    u ∈ imaginaryH2Subspace Q ρ a b ha hb ↔ conjugationH2 Q ρ a b ha hb u = -u :=
  mem_antiFixedSubspace (conjugationH2 Q ρ a b ha hb) u

instance imaginaryH2CompleteSpace : CompleteSpace (imaginaryH2Subspace Q ρ a b ha hb) :=
  FixedAntiFixed.antiFixedSubspace_complete (conjugationH2 Q ρ a b ha hb)

instance imaginaryH2InnerProductSpace : InnerProductSpace ℝ (imaginaryH2Subspace Q ρ a b ha hb) := by
  letI : InnerProductSpace ℝ (ComplexH2 Q ρ a b ha hb) :=
    InnerProductSpace.rclikeToReal ℂ (ComplexH2 Q ρ a b ha hb)
  exact Submodule.innerProductSpace (imaginaryH2Subspace Q ρ a b ha hb)

/-- Multiplication by i from the EXISTING fixed-real H2, with its original graph norm. -/
def realToImaginaryH2 : realH2Subspace Q ρ a b ha hb ≃ₗᵢ[ℝ] imaginaryH2Subspace Q ρ a b ha hb :=
  mulIEquiv (conjugationH2 Q ρ a b ha hb)
    (by intro u; simpa using conjugationH2_complex_smul Q ρ a b ha hb Complex.I u)

theorem realToImaginaryH2_original (u : realH2Subspace Q ρ a b ha hb) :
    (realToImaginaryH2 Q ρ a b ha hb u).1 = Complex.I • u.1 := rfl

theorem imaginaryH2_inner (u v : imaginaryH2Subspace Q ρ a b ha hb) :
    inner ℝ u v = (inner ℂ u.1 v.1).re := rfl

/-- Restriction of the literal original complex H2 inclusion, not a new lower map. -/
def imaginaryInclusion : imaginaryH2Subspace Q ρ a b ha hb →L[ℝ] imaginaryL2Subspace Q :=
  mapAntiFixed (conjugationH2 Q ρ a b ha hb) (conjugation Q)
    (HermitianSectionH2.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (fun u => (inclusion_conjugationH2 Q ρ a b ha hb u).symm)

theorem imaginaryInclusion_original (u : imaginaryH2Subspace Q ρ a b ha hb) :
    (imaginaryInclusion Q ρ a b ha hb u).1 =
      HermitianSectionH2.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem imaginaryInclusion_injective : Function.Injective (imaginaryInclusion Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact HermitianSectionH2.inclusion_injective (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb (congrArg Subtype.val h)

theorem imaginaryInclusion_norm_le (u : imaginaryH2Subspace Q ρ a b ha hb) :
    ‖imaginaryInclusion Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  HermitianSectionH2.inclusion_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

theorem imaginaryInclusion_mulI (u : realH2Subspace Q ρ a b ha hb) :
    imaginaryInclusion Q ρ a b ha hb (realToImaginaryH2 Q ρ a b ha hb u) =
      realToImaginaryL2 Q (MetricCotangentH2Real.realInclusion Q ρ a b ha hb u) := by
  apply Subtype.ext
  exact (HermitianSectionH2.inclusion (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb).map_smul Complex.I u.1

def imaginarySmoothH2 : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    imaginaryH2Subspace Q ρ a b ha hb :=
  (realToImaginaryH2 Q ρ a b ha hb).toLinearMap.comp (realSmoothH2 Q ρ a b ha hb)

theorem imaginarySmoothH2_original
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    (imaginarySmoothH2 Q ρ a b ha hb β).1 =
      HermitianSectionH2.smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a b ha hb (Complex.I • Q.fromRealForm β) :=
  ((HermitianSectionH2.smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb).map_smul Complex.I (Q.fromRealForm β)).symm

theorem imaginarySmoothH2_norm
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    ‖imaginarySmoothH2 Q ρ a b ha hb β‖ = ‖realSmoothH2 Q ρ a b ha hb β‖ :=
  (realToImaginaryH2 Q ρ a b ha hb).norm_map _

theorem imaginaryInclusion_smooth
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    imaginaryInclusion Q ρ a b ha hb (imaginarySmoothH2 Q ρ a b ha hb β) =
      imaginarySmoothL2 Q β :=
  imaginaryInclusion_mulI Q ρ a b ha hb (realSmoothH2 Q ρ a b ha hb β)

theorem denseRange_imaginarySmoothH2 : DenseRange (imaginarySmoothH2 Q ρ a b ha hb) :=
  (realToImaginaryH2 Q ρ a b ha hb).surjective.denseRange.comp
    (denseRange_realSmoothH2 Q ρ a b ha hb) (realToImaginaryH2 Q ρ a b ha hb).continuous

theorem imaginarySmoothH2_injective : Function.Injective (imaginarySmoothH2 Q ρ a b ha hb) :=
  (realToImaginaryH2 Q ρ a b ha hb).injective.comp (realSmoothH2_injective Q ρ a b ha hb)


/-- The SAME adjacent complex jet projection restricted to imaginary coefficients. -/
def imaginaryToH1 : imaginaryH2Subspace Q ρ a b ha hb →L[ℝ]
    MetricCotangentImaginaryLow.imaginaryH1Subspace Q ρ a b ha hb :=
  mapAntiFixed (conjugationH2 Q ρ a b ha hb) (MetricCotangentH1Real.conjugationH1 Q ρ a b ha hb)
    (HermitianSectionH2.toH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (fun u => (MetricCotangentH2Real.toH1_conjugationH2 Q ρ a b ha hb u).symm)

theorem imaginaryToH1_original (u : imaginaryH2Subspace Q ρ a b ha hb) :
    (imaginaryToH1 Q ρ a b ha hb u).1 =
      HermitianSectionH2.toH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem imaginaryToH1_injective : Function.Injective (imaginaryToH1 Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact HermitianSectionH2.toH1_injective (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb (congrArg Subtype.val h)

theorem imaginaryToH1_norm_le (u : imaginaryH2Subspace Q ρ a b ha hb) :
    ‖imaginaryToH1 Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  HermitianSectionH2.toH1_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

theorem imaginaryToH1_mulI (u : realH2Subspace Q ρ a b ha hb) :
    imaginaryToH1 Q ρ a b ha hb (realToImaginaryH2 Q ρ a b ha hb u) =
      MetricCotangentImaginaryLow.realToImaginaryH1 Q ρ a b ha hb (MetricCotangentH2Real.realToH1 Q ρ a b ha hb u) := by
  apply Subtype.ext
  exact (HermitianSectionH2.toH1 (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb).map_smul Complex.I u.1

theorem imaginaryToH1_smooth
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    imaginaryToH1 Q ρ a b ha hb (imaginarySmoothH2 Q ρ a b ha hb β) =
      MetricCotangentImaginaryLow.imaginarySmoothH1 Q ρ a b ha hb β :=
  imaginaryToH1_mulI Q ρ a b ha hb (realSmoothH2 Q ρ a b ha hb β)

theorem imaginaryInclusion_eq_lower (u : imaginaryH2Subspace Q ρ a b ha hb) :
    imaginaryInclusion Q ρ a b ha hb u =
      MetricCotangentImaginaryLow.imaginaryInclusion Q ρ a b ha hb (imaginaryToH1 Q ρ a b ha hb u) := rfl

end IndexTheory.Index.MetricCotangentImaginaryH2

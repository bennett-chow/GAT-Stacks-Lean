import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.MetricCotangentImaginaryH2
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricCotangentImaginaryH3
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

open MetricCotangentH3Real
open MetricCotangentImaginaryLow
variable [I.Boundaryless]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)

private local instance : NormedSpace ℝ (ComplexH3 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexH3 Q ρ a b ha hb)

/-- The actual anti-fixed subspace of the literal original H3 graph. -/
def imaginaryH3Subspace : Submodule ℝ (ComplexH3 Q ρ a b ha hb) :=
  antiFixedSubspace (conjugationH3 Q ρ a b ha hb)

theorem mem_imaginaryH3Subspace (u : ComplexH3 Q ρ a b ha hb) :
    u ∈ imaginaryH3Subspace Q ρ a b ha hb ↔ conjugationH3 Q ρ a b ha hb u = -u :=
  mem_antiFixedSubspace (conjugationH3 Q ρ a b ha hb) u

instance imaginaryH3CompleteSpace : CompleteSpace (imaginaryH3Subspace Q ρ a b ha hb) :=
  FixedAntiFixed.antiFixedSubspace_complete (conjugationH3 Q ρ a b ha hb)

instance imaginaryH3InnerProductSpace : InnerProductSpace ℝ (imaginaryH3Subspace Q ρ a b ha hb) := by
  letI : InnerProductSpace ℝ (ComplexH3 Q ρ a b ha hb) :=
    InnerProductSpace.rclikeToReal ℂ (ComplexH3 Q ρ a b ha hb)
  exact Submodule.innerProductSpace (imaginaryH3Subspace Q ρ a b ha hb)

/-- Multiplication by i from the EXISTING fixed-real H3, with its original graph norm. -/
def realToImaginaryH3 :=
  mulIEquiv (X := ComplexH3 Q ρ a b ha hb) (conjugationH3 Q ρ a b ha hb)
    (by intro u; simpa using conjugationH3_complex_smul Q ρ a b ha hb Complex.I u)

theorem realToImaginaryH3_original (u : realH3Subspace Q ρ a b ha hb) :
    (realToImaginaryH3 Q ρ a b ha hb u).1 = Complex.I • u.1 := rfl

theorem imaginaryH3_inner (u v : imaginaryH3Subspace Q ρ a b ha hb) :
    inner ℝ u v = (inner ℂ u.1 v.1).re := rfl

/-- Restriction of the literal original complex H3 inclusion, not a new lower map. -/
def imaginaryInclusion : imaginaryH3Subspace Q ρ a b ha hb →L[ℝ] imaginaryL2Subspace Q :=
  mapAntiFixed (conjugationH3 Q ρ a b ha hb) (conjugation Q)
    (HermitianSectionH3.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (fun u => (inclusion_conjugationH3 Q ρ a b ha hb u).symm)

theorem imaginaryInclusion_original (u : imaginaryH3Subspace Q ρ a b ha hb) :
    (imaginaryInclusion Q ρ a b ha hb u).1 =
      HermitianSectionH3.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem imaginaryInclusion_injective : Function.Injective (imaginaryInclusion Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact HermitianSectionH3.inclusion_injective (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb (congrArg Subtype.val h)

theorem imaginaryInclusion_norm_le (u : imaginaryH3Subspace Q ρ a b ha hb) :
    ‖imaginaryInclusion Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  HermitianSectionH3.inclusion_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

theorem imaginaryInclusion_mulI (u : realH3Subspace Q ρ a b ha hb) :
    imaginaryInclusion Q ρ a b ha hb (realToImaginaryH3 Q ρ a b ha hb u) =
      realToImaginaryL2 Q (MetricCotangentH3Real.realInclusion Q ρ a b ha hb u) := by
  apply Subtype.ext
  exact (HermitianSectionH3.inclusion (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb).map_smul Complex.I u.1

def imaginarySmoothH3 : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    imaginaryH3Subspace Q ρ a b ha hb :=
  (realToImaginaryH3 Q ρ a b ha hb).toLinearMap.comp (realSmoothH3 Q ρ a b ha hb)

theorem imaginarySmoothH3_original
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    (imaginarySmoothH3 Q ρ a b ha hb β).1 =
      HermitianSectionH3.smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a b ha hb (Complex.I • Q.fromRealForm β) :=
  ((HermitianSectionH3.smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb).map_smul Complex.I (Q.fromRealForm β)).symm

theorem imaginarySmoothH3_norm
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    ‖imaginarySmoothH3 Q ρ a b ha hb β‖ = ‖realSmoothH3 Q ρ a b ha hb β‖ :=
  (realToImaginaryH3 Q ρ a b ha hb).norm_map _

theorem imaginaryInclusion_smooth
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    imaginaryInclusion Q ρ a b ha hb (imaginarySmoothH3 Q ρ a b ha hb β) =
      imaginarySmoothL2 Q β :=
  imaginaryInclusion_mulI Q ρ a b ha hb (realSmoothH3 Q ρ a b ha hb β)

theorem denseRange_imaginarySmoothH3 : DenseRange (imaginarySmoothH3 Q ρ a b ha hb) :=
  (realToImaginaryH3 Q ρ a b ha hb).surjective.denseRange.comp
    (denseRange_realSmoothH3 Q ρ a b ha hb) (realToImaginaryH3 Q ρ a b ha hb).continuous

theorem imaginarySmoothH3_injective : Function.Injective (imaginarySmoothH3 Q ρ a b ha hb) :=
  (realToImaginaryH3 Q ρ a b ha hb).injective.comp (realSmoothH3_injective Q ρ a b ha hb)


/-- The SAME adjacent complex jet projection restricted to imaginary coefficients. -/
def imaginaryToH2 : imaginaryH3Subspace Q ρ a b ha hb →L[ℝ]
    MetricCotangentImaginaryH2.imaginaryH2Subspace Q ρ a b ha hb :=
  mapAntiFixed (conjugationH3 Q ρ a b ha hb) (MetricCotangentH2Real.conjugationH2 Q ρ a b ha hb)
    (HermitianSectionH3.toH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (fun u => (MetricCotangentH3Real.toH2_conjugationH3 Q ρ a b ha hb u).symm)

theorem imaginaryToH2_original (u : imaginaryH3Subspace Q ρ a b ha hb) :
    (imaginaryToH2 Q ρ a b ha hb u).1 =
      HermitianSectionH3.toH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem imaginaryToH2_injective : Function.Injective (imaginaryToH2 Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact HermitianSectionH3.toH2_injective (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb (congrArg Subtype.val h)

theorem imaginaryToH2_norm_le (u : imaginaryH3Subspace Q ρ a b ha hb) :
    ‖imaginaryToH2 Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  HermitianSectionH3.toH2_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

theorem imaginaryToH2_mulI (u : realH3Subspace Q ρ a b ha hb) :
    imaginaryToH2 Q ρ a b ha hb (realToImaginaryH3 Q ρ a b ha hb u) =
      MetricCotangentImaginaryH2.realToImaginaryH2 Q ρ a b ha hb (MetricCotangentH3Real.realToH2 Q ρ a b ha hb u) := by
  apply Subtype.ext
  exact (HermitianSectionH3.toH2 (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb).map_smul Complex.I u.1

theorem imaginaryToH2_smooth
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    imaginaryToH2 Q ρ a b ha hb (imaginarySmoothH3 Q ρ a b ha hb β) =
      MetricCotangentImaginaryH2.imaginarySmoothH2 Q ρ a b ha hb β :=
  imaginaryToH2_mulI Q ρ a b ha hb (realSmoothH3 Q ρ a b ha hb β)

theorem imaginaryInclusion_eq_lower (u : imaginaryH3Subspace Q ρ a b ha hb) :
    imaginaryInclusion Q ρ a b ha hb u =
      MetricCotangentImaginaryH2.imaginaryInclusion Q ρ a b ha hb (imaginaryToH2 Q ρ a b ha hb u) := rfl

end IndexTheory.Index.MetricCotangentImaginaryH3

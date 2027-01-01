import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.MetricCotangentImaginaryH3
import IndexTheory.Index.MetricCotangentH4RealRellich
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricCotangentImaginaryH4
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open Spin4 MetricComplexCotangent MetricCotangentL2Real
open MetricCotangentConjugationScalar FixedAntiFixed
open scoped Manifold ContDiff Topology

private def mulI_of_conjugate_smul {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] (J : X →ₗᵢ[ℝ] X)
    (h : ∀ (c : ℂ) (x : X), J (c • x) = star c • J x) :=
  mulIEquiv J (fun x => (h Complex.I x).trans
    (congrArg (fun c : ℂ => c • J x) Complex.conj_I))

private theorem compact_transport_topological
    {X X' Y Y' : Type*} [Zero X] [TopologicalSpace X]
    [Zero X'] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (e : X → X') (ei : X' → X) (f : Y → Y') (T : X → Y) (T' : X' → Y')
    (hei : Continuous ei) (hei0 : ei 0 = 0) (hf : Continuous f)
    (hT : IsCompactOperator T) (he : ∀ v, e (ei v) = v)
    (hcomm : ∀ x, T' (e x) = f (T x)) : IsCompactOperator T' := by
  obtain ⟨K, hK, hpre⟩ := hT
  have h0 := hei.tendsto 0
  rw [hei0] at h0
  refine ⟨f '' K, hK.image hf, Filter.mem_of_superset (h0 hpre) ?_⟩
  intro v hv
  exact ⟨T (ei v), hv, (hcomm (ei v)).symm.trans (congrArg T' (he v))⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open MetricCotangentH4Real
open MetricCotangentImaginaryLow
variable [I.Boundaryless]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)

set_option backward.isDefEq.respectTransparency true
private local instance lowerH3NormedAddCommGroup : NormedAddCommGroup
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) := inferInstance

private local instance lowerH3ComplexInnerProductSpace : InnerProductSpace ℂ
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) :=
  HermitianSectionH3.h3InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb

private local instance lowerH3ComplexNormedSpace : NormedSpace ℂ
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) := inferInstance

private local instance lowerH3RealNormedSpace : NormedSpace ℝ
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb)

private local instance complexH4NormedAddCommGroup : NormedAddCommGroup
    (ComplexH4 Q ρ a b ha hb) :=
  Submodule.normedAddCommGroup (HermitianSectionH4.h4Submodule (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
private local instance complexH4SeminormedAddCommGroup : SeminormedAddCommGroup
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4NormedAddCommGroup Q ρ a b ha hb).toSeminormedAddCommGroup
private local instance complexH4MetricSpace : MetricSpace
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4NormedAddCommGroup Q ρ a b ha hb).toMetricSpace


private local instance complexH4ComplexInnerProductSpace : InnerProductSpace ℂ
    (ComplexH4 Q ρ a b ha hb) :=
  HermitianSectionH4.h4InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb

private local instance complexH4ComplexNormedSpace : NormedSpace ℂ
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4ComplexInnerProductSpace Q ρ a b ha hb).toNormedSpace


set_option synthInstance.maxHeartbeats 1000000 in
private local instance complexH4T2Space : T2Space (ComplexH4 Q ρ a b ha hb) :=
  T2Space.of_injective_continuous
    (HermitianSectionH4.toH3_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous


set_option synthInstance.maxHeartbeats 1000000 in
private local instance complexH4RealModule : Module ℝ (ComplexH4 Q ρ a b ha hb) :=
  Submodule.module' (HermitianSectionH4.h4Submodule (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)


private local instance complexH4RealNormedSpace : NormedSpace ℝ (ComplexH4 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexH4 Q ρ a b ha hb)


private local instance complexH4ScalarTower : IsScalarTower ℝ ℂ (ComplexH4 Q ρ a b ha hb) where
  smul_assoc c d u := Subtype.ext (smul_assoc c d u.1)


set_option backward.isDefEq.respectTransparency false

/-- The actual anti-fixed subspace of the literal original H4 graph. -/
def imaginaryH4Subspace : Submodule ℝ (ComplexH4 Q ρ a b ha hb) :=
  antiFixedSubspace (conjugationH4 Q ρ a b ha hb)

theorem mem_imaginaryH4Subspace (u : ComplexH4 Q ρ a b ha hb) :
    u ∈ imaginaryH4Subspace Q ρ a b ha hb ↔ conjugationH4 Q ρ a b ha hb u = -u :=
  mem_antiFixedSubspace (conjugationH4 Q ρ a b ha hb) u

instance imaginaryH4CompleteSpace : CompleteSpace (imaginaryH4Subspace Q ρ a b ha hb) :=
  FixedAntiFixed.antiFixedSubspace_complete (conjugationH4 Q ρ a b ha hb)

instance imaginaryH4InnerProductSpace : InnerProductSpace ℝ (imaginaryH4Subspace Q ρ a b ha hb) := by
  letI : InnerProductSpace ℝ (ComplexH4 Q ρ a b ha hb) :=
    InnerProductSpace.rclikeToReal ℂ (ComplexH4 Q ρ a b ha hb)
  exact Submodule.innerProductSpace (imaginaryH4Subspace Q ρ a b ha hb)

/-- Multiplication by i from the EXISTING fixed-real H4, with its original graph norm. -/
def realToImaginaryH4
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet) :=
  mulI_of_conjugate_smul (conjugationH4 Q ρ a b ha hb)
    (conjugationH4_complex_smul Q ρ a b ha hb)

theorem realToImaginaryH4_original (u : realH4Subspace Q ρ a b ha hb) :
    (realToImaginaryH4 Q ρ a b ha hb u).1 = Complex.I • u.1 := rfl

theorem imaginaryH4_inner (u v : imaginaryH4Subspace Q ρ a b ha hb) :
    inner ℝ u v = (inner ℂ u.1 v.1).re := rfl

/-- Restriction of the literal original complex H4 inclusion, not a new lower map. -/
def imaginaryInclusion
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet) :=
  mapAntiFixed (conjugationH4 Q ρ a b ha hb) (conjugation Q)
    (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (fun u => (inclusion_conjugationH4 Q ρ a b ha hb u).symm)

theorem imaginaryInclusion_original (u : imaginaryH4Subspace Q ρ a b ha hb) :
    (imaginaryInclusion Q ρ a b ha hb u).1 =
      HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem imaginaryInclusion_injective : Function.Injective (imaginaryInclusion Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact HermitianSectionH4.inclusion_injective (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb (congrArg Subtype.val h)

theorem imaginaryInclusion_norm_le (u : imaginaryH4Subspace Q ρ a b ha hb) :
    ‖imaginaryInclusion Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  HermitianSectionH4.inclusion_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

theorem imaginaryInclusion_mulI (u : realH4Subspace Q ρ a b ha hb) :
    imaginaryInclusion Q ρ a b ha hb (realToImaginaryH4 Q ρ a b ha hb u) =
      realToImaginaryL2 Q (MetricCotangentH4Real.realInclusion Q ρ a b ha hb u) := by
  apply Subtype.ext
  exact (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb).map_smul Complex.I u.1

def imaginarySmoothH4
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet) :=
  (realToImaginaryH4 Q ρ a b ha hb).toLinearMap.comp (realSmoothH4 Q ρ a b ha hb)

theorem imaginarySmoothH4_original
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    (imaginarySmoothH4 Q ρ a b ha hb β).1 =
      HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a b ha hb (Complex.I • Q.fromRealForm β) :=
  ((HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb).map_smul Complex.I (Q.fromRealForm β)).symm

theorem imaginarySmoothH4_norm
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    ‖imaginarySmoothH4 Q ρ a b ha hb β‖ = ‖realSmoothH4 Q ρ a b ha hb β‖ :=
  (realToImaginaryH4 Q ρ a b ha hb).norm_map _

theorem imaginaryInclusion_smooth
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    imaginaryInclusion Q ρ a b ha hb (imaginarySmoothH4 Q ρ a b ha hb β) =
      imaginarySmoothL2 Q β :=
  imaginaryInclusion_mulI Q ρ a b ha hb (realSmoothH4 Q ρ a b ha hb β)

theorem denseRange_imaginarySmoothH4 : DenseRange (imaginarySmoothH4 Q ρ a b ha hb) :=
  (realToImaginaryH4 Q ρ a b ha hb).surjective.denseRange.comp
    (denseRange_realSmoothH4 Q ρ a b ha hb) (realToImaginaryH4 Q ρ a b ha hb).continuous

theorem imaginarySmoothH4_injective : Function.Injective (imaginarySmoothH4 Q ρ a b ha hb) :=
  (realToImaginaryH4 Q ρ a b ha hb).injective.comp (realSmoothH4_injective Q ρ a b ha hb)


/-- The SAME adjacent complex jet projection restricted to imaginary coefficients. -/
def imaginaryToH3
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet) :=
  mapAntiFixed (conjugationH4 Q ρ a b ha hb) (MetricCotangentH3Real.conjugationH3 Q ρ a b ha hb)
    (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (fun u => (MetricCotangentH4Real.toH3_conjugationH4 Q ρ a b ha hb u).symm)

theorem imaginaryToH3_original (u : imaginaryH4Subspace Q ρ a b ha hb) :
    (imaginaryToH3 Q ρ a b ha hb u).1 =
      HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem imaginaryToH3_injective : Function.Injective (imaginaryToH3 Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact HermitianSectionH4.toH3_injective (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb (congrArg Subtype.val h)

theorem imaginaryToH3_norm_le (u : imaginaryH4Subspace Q ρ a b ha hb) :
    ‖imaginaryToH3 Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  HermitianSectionH4.toH3_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

theorem imaginaryToH3_mulI (u : realH4Subspace Q ρ a b ha hb) :
    imaginaryToH3 Q ρ a b ha hb (realToImaginaryH4 Q ρ a b ha hb u) =
      MetricCotangentImaginaryH3.realToImaginaryH3 Q ρ a b ha hb (MetricCotangentH4Real.realToH3 Q ρ a b ha hb u) := by
  apply Subtype.ext
  exact (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb).map_smul Complex.I u.1

theorem imaginaryToH3_smooth
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    imaginaryToH3 Q ρ a b ha hb (imaginarySmoothH4 Q ρ a b ha hb β) =
      MetricCotangentImaginaryH3.imaginarySmoothH3 Q ρ a b ha hb β :=
  imaginaryToH3_mulI Q ρ a b ha hb (realSmoothH4 Q ρ a b ha hb β)

theorem imaginaryInclusion_eq_lower (u : imaginaryH4Subspace Q ρ a b ha hb) :
    imaginaryInclusion Q ρ a b ha hb u =
      MetricCotangentImaginaryH3.imaginaryInclusion Q ρ a b ha hb (imaginaryToH3 Q ρ a b ha hb u) := rfl


private local instance dimensionPositive : NeZero (Module.finrank ℝ R4) :=
  ⟨by simp [MetricComplexCotangent.R4]⟩

/-- Actual imaginary H4-to-H3 compactness is transported from the genuine original
real H4-to-H3 map through multiplication-by-i isometries. -/
theorem isCompactOperator_imaginaryToH3
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet) :
    IsCompactOperator (imaginaryToH3 Q ρ a b ha hb) :=
  compact_transport_topological
    (realToImaginaryH4 Q ρ a b ha hb) (realToImaginaryH4 Q ρ a b ha hb).symm
    (MetricCotangentImaginaryH3.realToImaginaryH3 Q ρ a b ha hb)
    (MetricCotangentH4Real.realToH3 Q ρ a b ha hb)
    (imaginaryToH3 Q ρ a b ha hb)
    (realToImaginaryH4 Q ρ a b ha hb).symm.continuous
    (realToImaginaryH4 Q ρ a b ha hb).symm.map_zero
    (MetricCotangentImaginaryH3.realToImaginaryH3 Q ρ a b ha hb).continuous
    (MetricCotangentH4RealRellich.isCompactOperator_realToH3 Q ρ a b ha hb)
    (realToImaginaryH4 Q ρ a b ha hb).apply_symm_apply
    (imaginaryToH3_mulI Q ρ a b ha hb)

end IndexTheory.Index.MetricCotangentImaginaryH4

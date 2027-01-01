import SpinCIndex.evidence.ProPublishedH1HeatConsumer


/-! Transparent names and inherited Hilbert structures for the ORIGINAL
published chiral H1 and L2 spaces. These aliases shorten instance matching;
all carriers, norms and operators remain definitionally the Pro objects. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4 WeakDirac4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedEnergySpacesConsumer

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩


include hb in
omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Fintype J] in
/-- The published cocycle support condition, typed for the actual positive
bundle trivialization before it is passed to Sobolev constructions. -/
theorem positiveBundleSupport :
    ∀ k, tsupport (ρ k) ⊆ (trivializationAt positiveSpinors C.positiveCore.Fiber (b k)).baseSet :=
  hb

include hb in
omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Fintype J] in
/-- The published cocycle support condition, typed for the actual negative
bundle trivialization before it is passed to Sobolev constructions. -/
theorem negativeBundleSupport :
    ∀ k, tsupport (ρ k) ⊆ (trivializationAt negativeSpinors C.negativeCore.Fiber (b k)).baseSet :=
  hb

/-- A transparent name for the original positive domain. -/
def positiveDomain : Type _ := H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

/-- The unchanged inherited NormedAddCommGroup structure. -/
instance positiveDomainGroup : NormedAddCommGroup (positiveDomain (C := C) g ρ a b ha hb) :=
  inferInstanceAs (NormedAddCommGroup (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)))

/-- The unchanged inherited InnerProductSpace ℂ structure. -/
instance positiveDomainInner : InnerProductSpace ℂ (positiveDomain (C := C) g ρ a b ha hb) :=
  inferInstanceAs (InnerProductSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)))

/-- The unchanged inherited NormedSpace ℂ structure. -/
instance positiveDomainNormed : NormedSpace ℂ (positiveDomain (C := C) g ρ a b ha hb) :=
  inferInstanceAs (NormedSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)))

/-- Completeness of the original published domain. -/
instance positiveDomainComplete : CompleteSpace (positiveDomain (C := C) g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb

/-- A transparent name for the original positive L2 space. -/
abbrev positiveSpace : Type _ := PositiveL2Space C g


/-- A transparent name for the original negative domain. -/
def negativeDomain : Type _ := H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

/-- The unchanged inherited NormedAddCommGroup structure. -/
instance negativeDomainGroup : NormedAddCommGroup (negativeDomain (C := C) g ρ a b ha hb) :=
  inferInstanceAs (NormedAddCommGroup (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)))

/-- The unchanged inherited InnerProductSpace ℂ structure. -/
instance negativeDomainInner : InnerProductSpace ℂ (negativeDomain (C := C) g ρ a b ha hb) :=
  inferInstanceAs (InnerProductSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)))

/-- The unchanged inherited NormedSpace ℂ structure. -/
instance negativeDomainNormed : NormedSpace ℂ (negativeDomain (C := C) g ρ a b ha hb) :=
  inferInstanceAs (NormedSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)))

/-- Completeness of the original published domain. -/
instance negativeDomainComplete : CompleteSpace (negativeDomain (C := C) g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

/-- A transparent name for the original negative L2 space. -/
abbrev negativeSpace : Type _ := NegativeL2Space C g


/-- The original canonical positive H1-to-L2 inclusion. -/
def positiveInclusion : positiveDomain (C := C) g ρ a b ha hb →L[ℂ] positiveSpace (C := C) g :=
  inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

/-- The original positive H1 Dirac operator for the same connection. -/
def positiveDirac : positiveDomain (C := C) g ρ a b ha hb →L[ℂ] negativeSpace (C := C) g :=
  positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
    (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb

/-- The original canonical negative H1-to-L2 inclusion. -/
def negativeInclusion : negativeDomain (C := C) g ρ a b ha hb →L[ℂ] negativeSpace (C := C) g :=
  inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

/-- The original negative H1 Dirac operator for the same connection. -/
def negativeDirac : negativeDomain (C := C) g ρ a b ha hb →L[ℂ] positiveSpace (C := C) g :=
  negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
    (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb

/-- The original smooth section lift into the same positive H1 domain. -/
def positiveSmoothLift : PositiveSmoothL2 C g →ₗ[ℂ] positiveDomain (C := C) g ρ a b ha hb :=
  smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha
    (positiveBundleSupport ρ b hb)

/-- The original smooth lift retains precisely its original L2 image. -/
theorem positiveInclusion_smooth (s : PositiveSmoothL2 C g) :
    positiveInclusion g ρ a b ha hb (positiveSmoothLift g ρ a b ha hb s) =
      positiveSmoothEmbedding C g s := rfl

/-- The named first-order map has exactly the original smooth Dirac action. -/
theorem positiveDirac_smooth (s : PositiveSmoothL2 C g) :
    positiveDirac g q hm hq β ρ a b ha hb (positiveSmoothLift g ρ a b ha hb s) =
      negativeSmoothEmbedding C g (positiveTestOperator
        (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) s) := by
  have h := positiveH1Dirac_smooth C (perturbedGeometricForms g q hm hq β) g q hm
    (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb s
  exact h

/-- The original smooth section lift into the same negative H1 domain. -/
def negativeSmoothLift : NegativeSmoothL2 C g →ₗ[ℂ] negativeDomain (C := C) g ρ a b ha hb :=
  smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha
    (negativeBundleSupport ρ b hb)

/-- The original smooth lift retains precisely its original L2 image. -/
theorem negativeInclusion_smooth (s : NegativeSmoothL2 C g) :
    negativeInclusion g ρ a b ha hb (negativeSmoothLift g ρ a b ha hb s) =
      negativeSmoothEmbedding C g s := rfl

/-- The named first-order map has exactly the original smooth Dirac action. -/
theorem negativeDirac_smooth (s : NegativeSmoothL2 C g) :
    negativeDirac g q hm hq β ρ a b ha hb (negativeSmoothLift g ρ a b ha hb s) =
      positiveSmoothEmbedding C g (negativeTestOperator
        (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) s) := by
  have h := negativeH1Dirac_smooth C (perturbedGeometricForms g q hm hq β) g q hm
    (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb s
  exact h

/-- The original shifted-energy coercivity on the named H1 domain. -/
theorem positiveCoercive :
    ∃ c : ℝ, 0 < c ∧ ∀ v : positiveDomain (C := C) g ρ a b ha hb,
      c * ‖v‖ ^ 2 ≤ ‖positiveInclusion g ρ a b ha hb v‖ ^ 2 +
        ‖positiveDirac g q hm hq β ρ a b ha hb v‖ ^ 2 :=
  (ProPublishedH1HeatConsumer.actualH1_coercive g q hm hq β ρ a b ha hb).1

/-- Compactness and density of the same original H1-to-L2 inclusion. -/
theorem positiveInclusion_compact_dense :
    IsCompactOperator (positiveInclusion (C := C) g ρ a b ha hb) ∧
      DenseRange (positiveInclusion (C := C) g ρ a b ha hb) := by
  constructor
  · exact HermitianSectionRellich.isCompactOperator_inclusion
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)
  · exact denseRange_inclusion
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

#check @positiveCoercive
#print axioms positiveCoercive
#check @positiveInclusion_compact_dense
#print axioms positiveInclusion_compact_dense

/-- The original shifted-energy coercivity on the named H1 domain. -/
theorem negativeCoercive :
    ∃ c : ℝ, 0 < c ∧ ∀ v : negativeDomain (C := C) g ρ a b ha hb,
      c * ‖v‖ ^ 2 ≤ ‖negativeInclusion g ρ a b ha hb v‖ ^ 2 +
        ‖negativeDirac g q hm hq β ρ a b ha hb v‖ ^ 2 :=
  (ProPublishedH1HeatConsumer.actualH1_coercive g q hm hq β ρ a b ha hb).2

/-- Compactness and density of the same original H1-to-L2 inclusion. -/
theorem negativeInclusion_compact_dense :
    IsCompactOperator (negativeInclusion (C := C) g ρ a b ha hb) ∧
      DenseRange (negativeInclusion (C := C) g ρ a b ha hb) := by
  constructor
  · exact HermitianSectionRellich.isCompactOperator_inclusion
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)
  · exact denseRange_inclusion
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

#check @negativeCoercive
#print axioms negativeCoercive
#check @negativeInclusion_compact_dense
#print axioms negativeInclusion_compact_dense

#check @positiveDomain
#print axioms positiveDomain
#print positiveDomain

#check @positiveDomainGroup
#print axioms positiveDomainGroup
#print positiveDomainGroup

#check @positiveDomainInner
#print axioms positiveDomainInner
#print positiveDomainInner

#check @positiveDomainNormed
#print axioms positiveDomainNormed
#print positiveDomainNormed

#check @positiveDomainComplete
#print axioms positiveDomainComplete
#print positiveDomainComplete

#check @positiveSpace
#print axioms positiveSpace
#print positiveSpace


#check @negativeDomain
#print axioms negativeDomain
#print negativeDomain

#check @negativeDomainGroup
#print axioms negativeDomainGroup
#print negativeDomainGroup

#check @negativeDomainInner
#print axioms negativeDomainInner
#print negativeDomainInner

#check @negativeDomainNormed
#print axioms negativeDomainNormed
#print negativeDomainNormed

#check @negativeDomainComplete
#print axioms negativeDomainComplete
#print negativeDomainComplete

#check @negativeSpace
#print axioms negativeSpace
#print negativeSpace


#check @positiveInclusion
#print axioms positiveInclusion
#print positiveInclusion

#check @positiveDirac
#print axioms positiveDirac
#print positiveDirac

#check @negativeInclusion
#print axioms negativeInclusion
#print negativeInclusion

#check @negativeDirac
#print axioms negativeDirac
#print negativeDirac

#check @positiveBundleSupport
#print axioms positiveBundleSupport
#check @negativeBundleSupport
#print axioms negativeBundleSupport
#check @positiveSmoothLift
#print axioms positiveSmoothLift
#print positiveSmoothLift
#check @positiveInclusion_smooth
#print axioms positiveInclusion_smooth
#check @positiveDirac_smooth
#print axioms positiveDirac_smooth
#check @negativeSmoothLift
#print axioms negativeSmoothLift
#print negativeSmoothLift
#check @negativeInclusion_smooth
#print axioms negativeInclusion_smooth
#check @negativeDirac_smooth
#print axioms negativeDirac_smooth
end IndexTheory.SpinCIndex.ProPublishedEnergySpacesConsumer

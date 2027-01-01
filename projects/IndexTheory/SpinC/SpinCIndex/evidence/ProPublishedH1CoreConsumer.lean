import IndexTheory.Index.SpinorPerturbedPeetre4
import IndexTheory.SpinCIndex.SmoothEnergyCore

/-!
# Actual published Pro H¹ spaces as the Air energy cores

Uses Pro commit 16a2c77cd660536068bfe1e2614700b646e9e305, preserving the
original completed spaces, named Dirac maps, smooth maps and L² embeddings.
Every fixed smooth determinant perturbation is allowed, with no smallness
condition. Smooth weak eigenspinor regularity and H⁴ evaluation are not proved
or assumed by the core construction.
-/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedH1CoreConsumer

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [BoundarylessManifold I M]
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

/-- The positive smooth energy core on Pro's actual H¹ completion. All fields
are constructed from published geometric theorems, including Green pairing. -/
def actualPositiveCore :
    SmoothEnergyCore (E := PositiveSmoothL2 C g) (E' := NegativeSmoothL2 C g) (𝕜 := ℂ)
      (V := H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (H := PositiveL2Space C g) (F := NegativeL2Space C g)
      (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β))
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β)) := by
  refine {
    lift := smoothEmbeddingH1 I g ρ a b ha hb
    sourceEmbedding := positiveSmoothEmbedding C g
    targetEmbedding := negativeSmoothEmbedding C g
    inclusion_eq := fun s => inclusion_smoothEmbedding I g ρ a b ha hb s
    differential_eq := fun s => positiveH1Dirac_smooth C _ g q hm _ ρ a b ha hb s
    denseRange := denseRange_smoothEmbeddingH1 I g ρ a b ha hb
    formal_pairing := ?_ }
  intro s t
  simpa only [WeakDirac4.positiveTestOperator, WeakDirac4.negativeTestOperator, LinearIsometry.inner_map_map] using
    VariationGreen4.smoothL2_perturbed_green g q hm hq β s t

/-- The opposite actual H¹ core has the original negative smooth Dirac map. -/
def actualNegativeCore :
    SmoothEnergyCore (E := NegativeSmoothL2 C g) (E' := PositiveSmoothL2 C g) (𝕜 := ℂ)
      (V := H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (H := NegativeL2Space C g) (F := PositiveL2Space C g)
      (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β))
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β)) := by
  refine {
    lift := smoothEmbeddingH1 I g ρ a b ha hb
    sourceEmbedding := negativeSmoothEmbedding C g
    targetEmbedding := positiveSmoothEmbedding C g
    inclusion_eq := fun s => inclusion_smoothEmbedding I g ρ a b ha hb s
    differential_eq := fun s => negativeH1Dirac_smooth C _ g q hm _ ρ a b ha hb s
    denseRange := denseRange_smoothEmbeddingH1 I g ρ a b ha hb
    formal_pairing := ?_ }
  intro s t
  have h := congrArg (starRingEnd ℂ)
    (VariationGreen4.smoothL2_perturbed_green g q hm hq β t s)
  simpa only [WeakDirac4.positiveTestOperator, WeakDirac4.negativeTestOperator, LinearIsometry.inner_map_map, inner_conj_symm] using h.symm

/-- The actual positive core has precisely the original canonical embeddings. -/
theorem actualPositiveCore_embeddings :
    (actualPositiveCore g q hm hq β ρ a b ha hb).sourceEmbedding =
      positiveSmoothEmbedding C g ∧
    (actualPositiveCore g q hm hq β ρ a b ha hb).targetEmbedding =
      negativeSmoothEmbedding C g := ⟨rfl, rfl⟩

/-- The actual negative core has precisely the original canonical embeddings. -/
theorem actualNegativeCore_embeddings :
    (actualNegativeCore g q hm hq β ρ a b ha hb).sourceEmbedding =
      negativeSmoothEmbedding C g ∧
    (actualNegativeCore g q hm hq β ρ a b ha hb).targetEmbedding =
      positiveSmoothEmbedding C g := ⟨rfl, rfl⟩

#check @actualPositiveCore
#print axioms actualPositiveCore
#check @actualNegativeCore
#print axioms actualNegativeCore
#check @actualPositiveCore_embeddings
#print axioms actualPositiveCore_embeddings
#check @actualNegativeCore_embeddings
#print axioms actualNegativeCore_embeddings
#print actualPositiveCore
#print actualNegativeCore

end IndexTheory.SpinCIndex.ProPublishedH1CoreConsumer

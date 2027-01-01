import Continuation.SpinCCompatibility.Donor.H1Extension
import Continuation.SpinCCompatibility.Donor.DiracGlobalBound

/-! Selected donor declarations for the generic native H1 Dirac producer.
Exact revisions, source ranges and proof adaptations are in Evidence/donor-provenance.json. -/

noncomputable section
namespace IndexTheory.Index.Spin4.H1Dirac4
open Bundle DifferentialGeometry Filter Set
open HermitianSectionH1 WeakDirac4 H1Extension4 DiracChartEstimate4
open scoped Manifold ContDiff
open scoped IndexTheory.Index.ComplexSmoothSections
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} (C : SpinCCocycle4 I M ι)
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Genuine geometric existence, with no supplied operator bound. -/
theorem exists_positiveH1Dirac :
    ∃ D : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        NegativeL2Space C g,
      ∀ s : PositiveSmoothL2 C g, D (smoothEmbeddingH1 I g ρ a b ha hb s) =
        negativeSmoothEmbedding C g (positiveTestOperator A g q hm R s) := by
  exact (exists_norm_positiveTestOperator_le_H1 (I := I) (C := C)
    A g q hm R ρ a b ha hb).elim fun B hB =>
      (exists_unique_positiveH1Dirac C A g q hm R ρ a b ha hb B hB.1 hB.2).exists.imp
        (fun _ hD => hD.1)

/-- The actual complex-linear H1 Dirac map, independently of Fredholmness. -/
def positiveH1Dirac :
    H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      NegativeL2Space C g :=
  (exists_positiveH1Dirac C A g q hm R ρ a b ha hb).choose

@[simp] theorem positiveH1Dirac_smooth (s : PositiveSmoothL2 C g) :
    positiveH1Dirac C A g q hm R ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s) =
      negativeSmoothEmbedding C g (positiveTestOperator A g q hm R s) :=
  (exists_positiveH1Dirac C A g q hm R ρ a b ha hb).choose_spec s

/-- Density makes the actual map unique from its original smooth restriction. -/
theorem positiveH1Dirac_unique
    (D : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      NegativeL2Space C g)
    (hD : ∀ s : PositiveSmoothL2 C g, D (smoothEmbeddingH1 I g ρ a b ha hb s) =
      negativeSmoothEmbedding C g (positiveTestOperator A g q hm R s)) :
    D = positiveH1Dirac C A g q hm R ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
    (isClosed_eq D.continuous (positiveH1Dirac C A g q hm R ρ a b ha hb).continuous)
  intro s
  exact (hD s).trans (positiveH1Dirac_smooth C A g q hm R ρ a b ha hb s).symm

/-- Genuine geometric existence, with no supplied operator bound. -/
theorem exists_negativeH1Dirac :
    ∃ D : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        PositiveL2Space C g,
      ∀ s : NegativeSmoothL2 C g, D (smoothEmbeddingH1 I g ρ a b ha hb s) =
        positiveSmoothEmbedding C g (negativeTestOperator A g q hm R s) := by
  exact (exists_norm_negativeTestOperator_le_H1 (I := I) (C := C)
    A g q hm R ρ a b ha hb).elim fun B hB =>
      (exists_unique_negativeH1Dirac C A g q hm R ρ a b ha hb B hB.1 hB.2).exists.imp
        (fun _ hD => hD.1)

/-- The actual complex-linear H1 Dirac map, independently of Fredholmness. -/
def negativeH1Dirac :
    H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      PositiveL2Space C g :=
  (exists_negativeH1Dirac C A g q hm R ρ a b ha hb).choose

@[simp] theorem negativeH1Dirac_smooth (s : NegativeSmoothL2 C g) :
    negativeH1Dirac C A g q hm R ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s) =
      positiveSmoothEmbedding C g (negativeTestOperator A g q hm R s) :=
  (exists_negativeH1Dirac C A g q hm R ρ a b ha hb).choose_spec s

/-- Density makes the actual map unique from its original smooth restriction. -/
theorem negativeH1Dirac_unique
    (D : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      PositiveL2Space C g)
    (hD : ∀ s : NegativeSmoothL2 C g, D (smoothEmbeddingH1 I g ρ a b ha hb s) =
      positiveSmoothEmbedding C g (negativeTestOperator A g q hm R s)) :
    D = negativeH1Dirac C A g q hm R ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
    (isClosed_eq D.continuous (negativeH1Dirac C A g q hm R ρ a b ha hb).continuous)
  intro s
  exact (hD s).trans (negativeH1Dirac_smooth C A g q hm R ρ a b ha hb s).symm

end IndexTheory.Index.Spin4.H1Dirac4

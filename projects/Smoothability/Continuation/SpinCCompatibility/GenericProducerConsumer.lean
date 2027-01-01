import Continuation.SpinCCompatibility.Donor.NamedH1

/-! Independent generic consumer: arbitrary SpinC data, with no Spin lift or supplied bound. -/
noncomputable section
open Bundle DifferentialGeometry Filter Set
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 WeakDirac4 H1Dirac4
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

example :
    ∃ D : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
        NegativeL2Space C g,
      ∀ ψ : PositiveSmoothL2 C g, D (smoothEmbeddingH1 I g ρ a b ha hb ψ) =
        negativeSmoothEmbedding C g (positiveTestOperator A g q hm R ψ) :=
  exists_positiveH1Dirac C A g q hm R ρ a b ha hb

example :
    ∃ D : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        PositiveL2Space C g,
      ∀ ψ : NegativeSmoothL2 C g, D (smoothEmbeddingH1 I g ρ a b ha hb ψ) =
        positiveSmoothEmbedding C g (negativeTestOperator A g q hm R ψ) :=
  exists_negativeH1Dirac C A g q hm R ρ a b ha hb


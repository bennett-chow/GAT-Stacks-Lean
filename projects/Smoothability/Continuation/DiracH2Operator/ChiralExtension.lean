import Continuation.DiracH2Operator.AbstractExtension
import Continuation.DiracH2Completion.H2Density
import Continuation.SpinCCompatibility.Donor.NamedH1

/-! Direct concrete-spinor extension preserving original smooth and commuting-square laws.
The original bound is expressed pointwise; no generic bundle adapter is imported. -/
noncomputable section
namespace IndexTheory.Index.Spin4.H2DiracExtension4
open Bundle DifferentialGeometry
open HermitianSectionL2 HermitianSectionH1 WeakDirac4 H1Dirac4
open DifferentialGeometry.Integral.Measure
open scoped IndexTheory.Index.ComplexSmoothSections
open scoped Manifold ContDiff
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} (C : SpinCCocycle4 I M ι)
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance positiveOldH1Complete :
    CompleteSpace (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb

private local instance negativeOldH1Complete :
    CompleteSpace (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

private local instance positiveH2BoundedSMul :
    IsBoundedSMul ℂ (HermitianSectionH2.H2 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) := by
  unfold HermitianSectionH2.H2 HermitianSectionH2.h2Submodule
  infer_instance

private local instance negativeH2BoundedSMul :
    IsBoundedSMul ℂ (HermitianSectionH2.H2 (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g ρ a b ha hb) := by
  unfold HermitianSectionH2.H2 HermitianSectionH2.h2Submodule
  infer_instance

/-- A proved smooth bound extends the actual positive Dirac uniquely from
the original H2 to the old negative H1, retaining its canonical H1-to-L2 map. -/
theorem exists_unique_positive_H2Dirac_of_bound_pointwise
    {K : ℝ} (_hK : 0 ≤ K)
    (hbound : ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ ≤
        K * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖) :
    ∃! D₂ : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb →L[ℂ]
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g,
        D₂ (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (D₂ u) =
        positiveH1Dirac C A g q hm R ρ a b ha hb
          (HermitianSectionH2.toH1 I g ρ a b ha hb u)) ∧
      (∀ u, ‖D₂ u‖ ≤ K * ‖u‖) := by
  have hcomm (ψ : PositiveSmoothL2 C g) :
      inclusion I g ρ a b ha hb
        (smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R ψ)) =
      positiveH1Dirac C A g q hm R ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb
          (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb ψ)) := by
    exact (positiveH1Dirac_smooth C A g q hm R ρ a b ha hb ψ).symm
  exact Smoothability.DiracH2Operator.exists_unique_extension_with_square_pointwise
    (𝕜 := ℂ) (S := PositiveSmoothL2 C g)
    (X := HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb)
    (Y := H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (Z := NegativeL2Space C g)
    ((smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).comp (positiveTestOperator A g q hm R))
    (HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH2.denseRange_smoothEmbeddingH2 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    ((positiveH1Dirac C A g q hm R ρ a b ha hb).comp
      (HermitianSectionH2.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb))
    hcomm hbound

/-- A proved smooth bound extends the actual negative Dirac uniquely from
the original H2 to the old positive H1, retaining its canonical H1-to-L2 map. -/
theorem exists_unique_negative_H2Dirac_of_bound_pointwise
    {K : ℝ} (_hK : 0 ≤ K)
    (hbound : ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ ≤
        K * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖) :
    ∃! D₂ : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb →L[ℂ]
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g,
        D₂ (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (D₂ u) =
        negativeH1Dirac C A g q hm R ρ a b ha hb
          (HermitianSectionH2.toH1 I g ρ a b ha hb u)) ∧
      (∀ u, ‖D₂ u‖ ≤ K * ‖u‖) := by
  have hcomm (ψ : NegativeSmoothL2 C g) :
      inclusion I g ρ a b ha hb
        (smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R ψ)) =
      negativeH1Dirac C A g q hm R ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb
          (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb ψ)) := by
    exact (negativeH1Dirac_smooth C A g q hm R ρ a b ha hb ψ).symm
  exact Smoothability.DiracH2Operator.exists_unique_extension_with_square_pointwise
    (𝕜 := ℂ) (S := NegativeSmoothL2 C g)
    (X := HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb)
    (Y := H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (Z := PositiveL2Space C g)
    ((smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb).comp (negativeTestOperator A g q hm R))
    (HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH2.denseRange_smoothEmbeddingH2 (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    ((negativeH1Dirac C A g q hm R ρ a b ha hb).comp
      (HermitianSectionH2.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb))
    hcomm hbound

end IndexTheory.Index.Spin4.H2DiracExtension4

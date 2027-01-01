import IndexTheory.Index.SpinorH3UpperRealization4

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.H3Realization4
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH2 WeakDirac4 H1Dirac4 H3Dirac4
open BundleDiracComposition4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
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
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (R : SpinCFrameRegularity4 A g q) [SigmaCompactSpace M] [BoundarylessManifold I M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Named bounded complex Dirac map on the unchanged minimal H3 and H2. -/
def positiveH3Dirac :
    HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb :=
  (exists_unique_positive_H3Dirac (C := C) g q hm hq A R ρ a b ha hb).choose_spec.2.choose

@[simp] theorem positiveH3Dirac_smooth (s : PositiveSmoothL2 C g) :
    positiveH3Dirac C A g q hm hq R ρ a b ha hb (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
      smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s) := by
  have hall := exists_unique_positive_H3Dirac (C := C) g q hm hq A R ρ a b ha hb
  have hs := hall.choose_spec.2.choose_spec
  exact hs.1.1 s

/-- The completed original-L2 diagram uses the SAME original H1 Dirac. -/
theorem positiveH3Dirac_inclusion
    (u : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    inclusion I g ρ a b ha hb (positiveH3Dirac C A g q hm hq R ρ a b ha hb u) =
      positiveH1Dirac C A g q hm R ρ a b ha hb (HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) := by
  have hall := exists_unique_positive_H3Dirac (C := C) g q hm hq A R ρ a b ha hb
  have hs := hall.choose_spec.2.choose_spec
  exact hs.1.2.1 u

/-- Original smooth density uniquely determines this bounded realization. -/
theorem positiveH3Dirac_unique
    (D : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD : ∀ s : PositiveSmoothL2 C g,
      D (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
        smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator A g q hm R s)) :
    D = positiveH3Dirac C A g q hm hq R ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq D.continuous (positiveH3Dirac C A g q hm hq R ρ a b ha hb).continuous)
  intro s
  exact (hD s).trans (positiveH3Dirac_smooth C A g q hm hq R ρ a b ha hb s).symm

/-- Named bounded complex Dirac map on the unchanged minimal H3 and H2. -/
def negativeH3Dirac :
    HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb :=
  (exists_unique_negative_H3Dirac (C := C) g q hm hq A R ρ a b ha hb).choose_spec.2.choose

@[simp] theorem negativeH3Dirac_smooth (s : NegativeSmoothL2 C g) :
    negativeH3Dirac C A g q hm hq R ρ a b ha hb (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
      smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s) := by
  have hall := exists_unique_negative_H3Dirac (C := C) g q hm hq A R ρ a b ha hb
  have hs := hall.choose_spec.2.choose_spec
  exact hs.1.1 s

/-- The completed original-L2 diagram uses the SAME original H1 Dirac. -/
theorem negativeH3Dirac_inclusion
    (u : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    inclusion I g ρ a b ha hb (negativeH3Dirac C A g q hm hq R ρ a b ha hb u) =
      negativeH1Dirac C A g q hm R ρ a b ha hb (HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) := by
  have hall := exists_unique_negative_H3Dirac (C := C) g q hm hq A R ρ a b ha hb
  have hs := hall.choose_spec.2.choose_spec
  exact hs.1.2.1 u

/-- Original smooth density uniquely determines this bounded realization. -/
theorem negativeH3Dirac_unique
    (D : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hD : ∀ s : NegativeSmoothL2 C g,
      D (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
        smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator A g q hm R s)) :
    D = negativeH3Dirac C A g q hm hq R ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq D.continuous (negativeH3Dirac C A g q hm hq R ρ a b ha hb).continuous)
  intro s
  exact (hD s).trans (negativeH3Dirac_smooth C A g q hm hq R ρ a b ha hb s).symm

end IndexTheory.Index.Spin4.H3Realization4

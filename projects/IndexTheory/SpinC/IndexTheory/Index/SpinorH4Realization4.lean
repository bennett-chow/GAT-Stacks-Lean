import IndexTheory.Index.SpinorH4UpperRealization4

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H4Realization4
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH3 WeakDirac4 H1Dirac4 H4Dirac4
open BundleDiracComposition4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private theorem dense_clm_ext {S X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : S → X) (he : DenseRange e) (P Q : X →L[ℂ] Y)
    (h : ∀ s, P (e s) = Q (e s)) : P = Q := by
  apply ContinuousLinearMap.ext
  intro x
  exact isClosed_property he (isClosed_eq P.continuous Q.continuous) h x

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

/-- Named bounded complex Dirac map on the unchanged minimal H4 and H3. -/
def positiveH4Dirac :
    HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb :=
  (exists_unique_positive_H4Dirac (C := C) g q hm hq A R ρ a b ha hb).choose_spec.2.choose

@[simp] theorem positiveH4Dirac_smooth (s : PositiveSmoothL2 C g) :
    positiveH4Dirac C A g q hm hq R ρ a b ha hb (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
      smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s) := by
  have hall := exists_unique_positive_H4Dirac (C := C) g q hm hq A R ρ a b ha hb
  have hs := hall.choose_spec.2.choose_spec
  exact hs.1.1 s

/-- The completed original-L2 diagram uses the SAME original H1 Dirac. -/
theorem positiveH4Dirac_inclusion
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveH4Dirac C A g q hm hq R ρ a b ha hb u) =
      positiveH1Dirac C A g q hm R ρ a b ha hb (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) := by
  have hall := exists_unique_positive_H4Dirac (C := C) g q hm hq A R ρ a b ha hb
  have hs := hall.choose_spec.2.choose_spec
  exact hs.1.2.1 u

/-- Original smooth density uniquely determines this bounded realization. -/
theorem positiveH4Dirac_unique
    (D : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD : ∀ s : PositiveSmoothL2 C g,
      D (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
        smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)) :
    D = positiveH4Dirac C A g q hm hq R ρ a b ha hb := by
  exact dense_clm_ext
    (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    D (positiveH4Dirac C A g q hm hq R ρ a b ha hb)
    (fun s => (hD s).trans (positiveH4Dirac_smooth C A g q hm hq R ρ a b ha hb s).symm)

/-- Named bounded complex Dirac map on the unchanged minimal H4 and H3. -/
def negativeH4Dirac :
    HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb :=
  (exists_unique_negative_H4Dirac (C := C) g q hm hq A R ρ a b ha hb).choose_spec.2.choose

@[simp] theorem negativeH4Dirac_smooth (s : NegativeSmoothL2 C g) :
    negativeH4Dirac C A g q hm hq R ρ a b ha hb (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
      smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s) := by
  have hall := exists_unique_negative_H4Dirac (C := C) g q hm hq A R ρ a b ha hb
  have hs := hall.choose_spec.2.choose_spec
  exact hs.1.1 s

/-- The completed original-L2 diagram uses the SAME original H1 Dirac. -/
theorem negativeH4Dirac_inclusion
    (u : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeH4Dirac C A g q hm hq R ρ a b ha hb u) =
      negativeH1Dirac C A g q hm R ρ a b ha hb (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) := by
  have hall := exists_unique_negative_H4Dirac (C := C) g q hm hq A R ρ a b ha hb
  have hs := hall.choose_spec.2.choose_spec
  exact hs.1.2.1 u

/-- Original smooth density uniquely determines this bounded realization. -/
theorem negativeH4Dirac_unique
    (D : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hD : ∀ s : NegativeSmoothL2 C g,
      D (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
        smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)) :
    D = negativeH4Dirac C A g q hm hq R ρ a b ha hb := by
  exact dense_clm_ext
    (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    D (negativeH4Dirac C A g q hm hq R ρ a b ha hb)
    (fun s => (hD s).trans (negativeH4Dirac_smooth C A g q hm hq R ρ a b ha hb s).symm)

end IndexTheory.Index.Spin4.H4Realization4

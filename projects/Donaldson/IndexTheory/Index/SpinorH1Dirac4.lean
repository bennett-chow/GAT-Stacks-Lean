import IndexTheory.Index.SpinorDiracH1Bound4
import IndexTheory.Index.SpinorH1Extension4
import IndexTheory.Index.SpinorVariationGreen4

/-! Actual named bounded chiral Dirac operators on the original H1/L2 carriers.
The uniform bound is produced from geometry, not supplied. This construction
has no Fredholm/index conclusion and is independent of the numerical formula. -/
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option maxHeartbeats 4000000
noncomputable section
namespace IndexTheory.Index.Spin4.H1Dirac4
open Bundle DifferentialGeometry Filter Set
open HermitianSectionH1 WeakDirac4 H1Extension4 DiracChartEstimate4
open scoped Manifold ContDiff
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
  obtain ⟨B,hB,hbound⟩ := exists_norm_positiveTestOperator_le_H1 A g q hm R ρ a b ha hb
  obtain ⟨D,hD,_⟩ := exists_unique_positiveH1Dirac C A g q hm R ρ a b ha hb B hB hbound
  exact ⟨D,hD.1⟩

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
  rw [hD, positiveH1Dirac_smooth]

/-- Genuine geometric existence, with no supplied operator bound. -/
theorem exists_negativeH1Dirac :
    ∃ D : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
        PositiveL2Space C g,
      ∀ s : NegativeSmoothL2 C g, D (smoothEmbeddingH1 I g ρ a b ha hb s) =
        positiveSmoothEmbedding C g (negativeTestOperator A g q hm R s) := by
  obtain ⟨B,hB,hbound⟩ := exists_norm_negativeTestOperator_le_H1 A g q hm R ρ a b ha hb
  obtain ⟨D,hD,_⟩ := exists_unique_negativeH1Dirac C A g q hm R ρ a b ha hb B hB hbound
  exact ⟨D,hD.1⟩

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
  rw [hD, negativeH1Dirac_smooth]

variable [BoundarylessManifold I M]
  (hframe : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
open BundleDiracComposition4

/-- The actual named reference map lies in the original maximal weak graph. -/
theorem positiveH1Dirac_reference_mem_graph
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    (inclusion I g ρ a b ha hb u,
      positiveH1Dirac C (geometricForms g q hm hframe) g q hm
        (geometricForms_regularity g q hm hframe) ρ a b ha hb u) ∈
      plusTransposeGraph (geometricForms g q hm hframe) g q hm
        (geometricForms_regularity g q hm hframe) := by
  exact H1Extension4.positiveH1Dirac_mem_plusTransposeGraph C g q hm ρ a b ha hb hframe
    (positiveH1Dirac C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb)
    (positiveH1Dirac_smooth C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb) u

/-- The actual named reference map lies in the original maximal weak graph. -/
theorem negativeH1Dirac_reference_mem_graph
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    (inclusion I g ρ a b ha hb u,
      negativeH1Dirac C (geometricForms g q hm hframe) g q hm
        (geometricForms_regularity g q hm hframe) ρ a b ha hb u) ∈
      minusTransposeGraph (geometricForms g q hm hframe) g q hm
        (geometricForms_regularity g q hm hframe) := by
  exact H1Extension4.negativeH1Dirac_mem_minusTransposeGraph C g q hm ρ a b ha hb hframe
    (negativeH1Dirac C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb)
    (negativeH1Dirac_smooth C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb) u

/-- Original L2 Green identity for the two actual named reference H1 maps. -/
theorem reference_h1_green
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    let A0 := geometricForms g q hm hframe
    let R0 := geometricForms_regularity g q hm hframe
    inner ℂ (positiveH1Dirac C A0 g q hm R0 ρ a b ha hb u)
      (inclusion I g ρ a b ha hb v) =
    inner ℂ (inclusion I g ρ a b ha hb u)
      (negativeH1Dirac C A0 g q hm R0 ρ a b ha hb v) := by
  exact H1Extension4.h1_green C g q hm ρ a b ha hb hframe
    (positiveH1Dirac C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb)
    (negativeH1Dirac C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb)
    (positiveH1Dirac_smooth C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb)
    (negativeH1Dirac_smooth C (geometricForms g q hm hframe) g q hm
      (geometricForms_regularity g q hm hframe) ρ a b ha hb) u v

open VariationWeitzenbock4

set_option backward.isDefEq.respectTransparency false in
/-- Every actual fixed smooth determinant perturbation has the same original
H1-to-maximal-weak-graph inclusion, with its own geometric bounded operator. -/
theorem positiveH1Dirac_perturbed_mem_graph
    (β : SmoothRealOneForm (I := I) (M := M))
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    let Aβ := perturbedGeometricForms g q hm hframe β
    let Rβ := perturbedGeometricForms_regularity g q hm hframe β
    (inclusion I g ρ a b ha hb u,
      positiveH1Dirac C Aβ g q hm Rβ ρ a b ha hb u) ∈
      plusTransposeGraph Aβ g q hm Rβ := by
  let Aβ := perturbedGeometricForms g q hm hframe β
  let Rβ := perturbedGeometricForms_regularity g q hm hframe β
  let D := positiveH1Dirac C Aβ g q hm Rβ ρ a b ha hb
  have hclosed : IsClosed {u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb |
      (inclusion I g ρ a b ha hb u, D u) ∈ plusTransposeGraph Aβ g q hm Rβ} :=
    (isClosed_plusTransposeGraph Aβ g q hm Rβ).preimage
      ((inclusion I g ρ a b ha hb).continuous.prodMk D.continuous)
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb) hclosed
  intro s
  change (inclusion I g ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s),
    positiveH1Dirac C Aβ g q hm Rβ ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s)) ∈ _
  rw [inclusion_smoothEmbedding, positiveH1Dirac_smooth]
  exact VariationGreen4.smooth_mem_perturbedPlusTransposeGraph g q hm hframe β s

set_option backward.isDefEq.respectTransparency false in
/-- Every actual fixed smooth determinant perturbation has the same original
H1-to-maximal-weak-graph inclusion, with its own geometric bounded operator. -/
theorem negativeH1Dirac_perturbed_mem_graph
    (β : SmoothRealOneForm (I := I) (M := M))
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    let Aβ := perturbedGeometricForms g q hm hframe β
    let Rβ := perturbedGeometricForms_regularity g q hm hframe β
    (inclusion I g ρ a b ha hb u,
      negativeH1Dirac C Aβ g q hm Rβ ρ a b ha hb u) ∈
      minusTransposeGraph Aβ g q hm Rβ := by
  let Aβ := perturbedGeometricForms g q hm hframe β
  let Rβ := perturbedGeometricForms_regularity g q hm hframe β
  let D := negativeH1Dirac C Aβ g q hm Rβ ρ a b ha hb
  have hclosed : IsClosed {u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb |
      (inclusion I g ρ a b ha hb u, D u) ∈ minusTransposeGraph Aβ g q hm Rβ} :=
    (isClosed_minusTransposeGraph Aβ g q hm Rβ).preimage
      ((inclusion I g ρ a b ha hb).continuous.prodMk D.continuous)
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb) hclosed
  intro s
  change (inclusion I g ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s),
    negativeH1Dirac C Aβ g q hm Rβ ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s)) ∈ _
  rw [inclusion_smoothEmbedding, negativeH1Dirac_smooth]
  exact VariationGreen4.smooth_mem_perturbedMinusTransposeGraph g q hm hframe β s

set_option backward.isDefEq.respectTransparency false in
/-- Original L2 Green for the actual bounded H1 maps of any fixed smooth
perturbation. No Fredholmness or reverse weak-domain identification is used. -/
theorem perturbed_h1_green
    (β : SmoothRealOneForm (I := I) (M := M))
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    let Aβ := perturbedGeometricForms g q hm hframe β
    let Rβ := perturbedGeometricForms_regularity g q hm hframe β
    inner ℂ (positiveH1Dirac C Aβ g q hm Rβ ρ a b ha hb u)
      (inclusion I g ρ a b ha hb v) =
    inner ℂ (inclusion I g ρ a b ha hb u)
      (negativeH1Dirac C Aβ g q hm Rβ ρ a b ha hb v) := by
  let Aβ := perturbedGeometricForms g q hm hframe β
  let Rβ := perturbedGeometricForms_regularity g q hm hframe β
  let Dp := positiveH1Dirac C Aβ g q hm Rβ ρ a b ha hb
  let Dm := negativeH1Dirac C Aβ g q hm Rβ ρ a b ha hb
  have hmem := positiveH1Dirac_perturbed_mem_graph C g q hm ρ a b ha hb hframe β u
  have hclosed : IsClosed {v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb |
      inner ℂ (Dp u) (inclusion I g ρ a b ha hb v) =
        inner ℂ (inclusion I g ρ a b ha hb u) (Dm v)} :=
    isClosed_eq (continuous_const.inner (inclusion I g ρ a b ha hb).continuous)
      (continuous_const.inner Dm.continuous)
  apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb) hclosed
  intro s
  change inner ℂ (Dp u) (inclusion I g ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s)) =
    inner ℂ (inclusion I g ρ a b ha hb u)
      (negativeH1Dirac C Aβ g q hm Rβ ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s))
  rw [inclusion_smoothEmbedding, negativeH1Dirac_smooth]
  have ht := (mem_plusTransposeGraph _ _ _ _ _ _ _).mp hmem s
  have hc := congrArg star ht
  simpa only [← starRingEnd_apply, inner_conj_symm, negativeSmoothEmbedding] using hc.symm

end IndexTheory.Index.Spin4.H1Dirac4

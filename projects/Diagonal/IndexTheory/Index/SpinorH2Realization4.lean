import IndexTheory.Index.SpinorH2Dirac4
import IndexTheory.Index.SpinorReferenceH2Domain4
import IndexTheory.Index.SpinorReferenceGraphApproximation4
import IndexTheory.Index.FredholmRealizationComparison
import Mathlib.Tactic.Linter

/-! Named actual H2-to-original-H1 Dirac operators and comparison with the
original H1-to-L2 realization. Geometry proves boundedness and weak H2 gain;
the existing actual kernel/cokernel comparison supplies Fredholmness and index.
No numerical index formula or higher Sobolev theorem is used. -/
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.H2Realization4
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 WeakDirac4 H1Dirac4 H2DiracExtension4
open BundleDiracComposition4 ReferenceH2Domain4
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

/-- The named actual bounded complex Dirac map on the original minimal H2. -/
def positiveH2Dirac :
    HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb →L[ℂ]
      H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb :=
  (exists_unique_positive_H2Dirac C A g q hm hq R ρ a b ha hb).choose_spec.2.choose

@[simp] theorem positiveH2Dirac_smooth (s : PositiveSmoothL2 C g) :
    positiveH2Dirac C A g q hm hq R ρ a b ha hb
      (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s) =
    smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s) :=
  (exists_unique_positive_H2Dirac C A g q hm hq R ρ a b ha hb).choose_spec.2.choose_spec.1.1 s

/-- The completed diagram uses the literal old inclusions and old H1 operator. -/
theorem positiveH2Dirac_inclusion
    (u : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb) :
    inclusion I g ρ a b ha hb (positiveH2Dirac C A g q hm hq R ρ a b ha hb u) =
      positiveH1Dirac C A g q hm R ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb u) :=
  (exists_unique_positive_H2Dirac C A g q hm hq R ρ a b ha hb).choose_spec.2.choose_spec.1.2.1 u

/-- Original smooth density uniquely determines the actual bounded map. -/
theorem positiveH2Dirac_unique
    (D : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb →L[ℂ]
      H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD : ∀ s : PositiveSmoothL2 C g,
      D (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s) =
        smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)) :
    D = positiveH2Dirac C A g q hm hq R ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (HermitianSectionH2.denseRange_smoothEmbeddingH2 I g ρ a b ha hb)
    (isClosed_eq D.continuous (positiveH2Dirac C A g q hm hq R ρ a b ha hb).continuous)
  intro s
  rw [hD,positiveH2Dirac_smooth]

/-- The named actual bounded complex Dirac map on the original minimal H2. -/
def negativeH2Dirac :
    HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb →L[ℂ]
      H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb :=
  (exists_unique_negative_H2Dirac C A g q hm hq R ρ a b ha hb).choose_spec.2.choose

@[simp] theorem negativeH2Dirac_smooth (s : NegativeSmoothL2 C g) :
    negativeH2Dirac C A g q hm hq R ρ a b ha hb
      (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s) =
    smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s) :=
  (exists_unique_negative_H2Dirac C A g q hm hq R ρ a b ha hb).choose_spec.2.choose_spec.1.1 s

/-- The completed diagram uses the literal old inclusions and old H1 operator. -/
theorem negativeH2Dirac_inclusion
    (u : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb) :
    inclusion I g ρ a b ha hb (negativeH2Dirac C A g q hm hq R ρ a b ha hb u) =
      negativeH1Dirac C A g q hm R ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb u) :=
  (exists_unique_negative_H2Dirac C A g q hm hq R ρ a b ha hb).choose_spec.2.choose_spec.1.2.1 u

/-- Original smooth density uniquely determines the actual bounded map. -/
theorem negativeH2Dirac_unique
    (D : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb →L[ℂ]
      H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hD : ∀ s : NegativeSmoothL2 C g,
      D (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s) =
        smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)) :
    D = negativeH2Dirac C A g q hm hq R ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (HermitianSectionH2.denseRange_smoothEmbeddingH2 I g ρ a b ha hb)
    (isClosed_eq D.continuous (negativeH2Dirac C A g q hm hq R ρ a b ha hb).continuous)
  intro s
  rw [hD,negativeH2Dirac_smooth]

/-- The actual reference weak H2 theorem supplies the inhomogeneous regularity
premise of the existing realization comparison, on the literal old H1 domain. -/
theorem positive_reference_inhomogeneous_regularity
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD : positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb u = inclusion I g ρ a b ha hb f) :
    u ∈ (HermitianSectionH2.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb).range := by
  have hgraph := positiveH1Dirac_reference_mem_graph C g q hm ρ a b ha hb hq u
  rw [hD] at hgraph
  have hlift := exists_unique_positive_referenceH2_lift (C := C)
    g q hm hq ρ a b ha hb (inclusion I g ρ a b ha hb u) f hgraph
  obtain ⟨v,⟨hvi,_⟩,_⟩ := hlift
  exact ⟨v,inclusion_injective I g ρ a b ha hb hvi⟩

/-- The same genuine inhomogeneous regularity holds in the opposite chirality. -/
theorem negative_reference_inhomogeneous_regularity
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hD : negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb u = inclusion I g ρ a b ha hb f) :
    u ∈ (HermitianSectionH2.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).range := by
  have hgraph := negativeH1Dirac_reference_mem_graph C g q hm ρ a b ha hb hq u
  rw [hD] at hgraph
  have hlift := exists_unique_negative_referenceH2_lift (C := C)
    g q hm hq ρ a b ha hb (inclusion I g ρ a b ha hb u) f hgraph
  obtain ⟨v,⟨hvi,_⟩,_⟩ := hlift
  exact ⟨v,inclusion_injective I g ρ a b ha hb hvi⟩

set_option backward.isDefEq.respectTransparency false in
/-- Actual positive reference H2 Fredholmness and the SAME genuine complex
index as the original H1 realization. All analytic premises are produced by
geometry. No numerical index formula, higher compact inclusion or new generic
kernel/cokernel theorem is used. -/
theorem reference_H2_fredholm_and_index :
    let A0 := geometricForms g q hm hq
    let R0 := geometricForms_regularity g q hm hq
    let D2 := positiveH2Dirac C A0 g q hm hq R0 ρ a b ha hb
    let D1 := positiveH1Dirac C A0 g q hm R0 ρ a b ha hb
    D2.IsFredholm ∧ D2.toLinearMap.index = D1.toLinearMap.index := by
  let A0 := geometricForms g q hm hq
  let R0 := geometricForms_regularity g q hm hq
  let D2 := positiveH2Dirac C A0 g q hm hq R0 ρ a b ha hb
  let D1 := positiveH1Dirac C A0 g q hm R0 ρ a b ha hb
  let jE := HermitianSectionH2.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb
  let jF := inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let : NormedSpace ℂ (HermitianSectionH2.H2 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
  let : CompleteSpace (HermitianSectionH2.H2 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH2.h2Complete I g ρ a b ha hb
  let : CompleteSpace (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb) := HermitianSectionH1.h1Complete I g ρ a b ha hb
  have hc : ∀ v, D1 (jE v) = jF (D2 v) :=
    fun v => (positiveH2Dirac_inclusion C A0 g q hm hq R0 ρ a b ha hb v).symm
  have hreg : ∀ u f, D1 u = jF f → u ∈ jE.range :=
    positive_reference_inhomogeneous_regularity C g q hm hq ρ a b ha hb
  have hD1 : D1.IsFredholm :=
    (ReferenceGraphApproximation4.reference_fredholm_and_index (C := C)
      g q hm hq ρ a b ha hb).1
  have hjE : Function.Injective jE := HermitianSectionH2.toH1_injective I g ρ a b ha hb
  have hjF : Function.Injective jF := inclusion_injective I g ρ a b ha hb
  have hdense : DenseRange jF := denseRange_inclusion I g ρ a b ha hb
  exact ⟨RealizationComparison.isFredholm D2 D1 jE jF hc hjE hjF hreg hD1 hdense,
    RealizationComparison.index_eq D2 D1 jE jF hc hjE hjF hreg hD1 hdense⟩

end IndexTheory.Index.Spin4.H2Realization4
#lint- only unusedArguments simpNF synTaut

import IndexTheory.Index.SpinorH4Dirac4
import IndexTheory.Index.SpinorH3Realization4
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.H4UpperAssembly
private theorem scalar_graph_norm_bound {T : Type*} [Fintype T]
    (x y : ℝ) (v : T → ℝ) (hy : 0 ≤ y)
    (hv : ∀ t, 0 ≤ v t) (heq : x^2 = y^2 + ∑ t, (v t)^2) :
    x ≤ y + ∑ t, v t := by
  have hs := Finset.sum_nonneg (fun t (_ : t ∈ Finset.univ) => hv t)
  have hs2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun t _ => hv t)
  nlinarith only [heq,hs2,hy,hs,mul_nonneg hy hs]

open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E) => EuclideanSpace.single j (1 : ℝ))
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

private theorem smooth_H3_norm_le_H2_add_thirdJets
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hb s‖ +
        ∑ ji, ‖(HermitianSectionH3.graphMap I g ρ a b ha hb s).snd ji‖ := by
  exact scalar_graph_norm_bound _ _ _ (norm_nonneg _)
    (fun _ => norm_nonneg _)
    (HermitianSectionH3.smoothEmbeddingH3_norm_sq I g ρ a b ha hb s)

end IndexTheory.Index.H4UpperAssembly

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.H4FiniteAssembly
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionH2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
  {V W : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
  [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℂ (W x)] [∀ x, Module ℝ (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℂ G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I] [UnitaryAtlas G W]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hbV : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
  (hbW : ∀ j, tsupport (ρ j) ⊆ (trivializationAt G W (b j)).baseSet)


private theorem smooth_bound_of_coordinate_bounds
    (T : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
      SmoothL2 (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    (B : ℝ) (hB : 0 ≤ B)
    (hbase : ∀ s, ‖smoothEmbeddingH2 (F := G) (V := W) I g ρ a b ha hbW (T s)‖ ≤
      B * ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖)
    (hcoords : ∀ ji : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))),
      ∃ D : ℝ, 0 ≤ D ∧ ∀ s,
        ‖(HermitianSectionH3.graphMap (F := G) (V := W) I g ρ a b ha hbW (T s)).snd ji‖ ≤
          D * ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s,
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := G) (V := W) I g ρ a b ha hbW (T s)‖ ≤
        K * ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖ := by
  classical
  choose D hD hDb using hcoords
  refine ⟨B+∑ ji,D ji,add_nonneg hB (Finset.sum_nonneg fun ji _ => hD ji),?_⟩
  intro s
  have hrough := H4UpperAssembly.smooth_H3_norm_le_H2_add_thirdJets (F := G) (V := W)
    I g ρ a b ha hbW (T s)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ji _ => hDb ji s)
  have hh := hrough.trans (add_le_add (hbase s) hsum)
  have hscalar (x : ℝ) : B*x + (∑ ji,D ji*x) = (B+∑ ji,D ji)*x := by
    rw [add_mul,Finset.sum_mul]
  exact hh.trans_eq (hscalar _)
end IndexTheory.Index.H4FiniteAssembly
namespace IndexTheory.Index.Spin4.H4Dirac4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 WeakDirac4
open FirstOrderGraphMollification ChartCoefficients4 ChartCoefficientExtension4
open WeakLocalization4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun i : Fin (Module.finrank ℝ E4) => EuclideanSpace.single i (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
include hq in
/-- The actual smooth positive Dirac operator is uniformly bounded from the
literal H4 norm to the literal H3 norm, for the supplied smooth A/R. -/
theorem exists_positive_smooth_H4_H3_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ ≤
        K * ‖HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
  have hbaseInfo := H3Dirac4.exists_positive_smooth_H3_H2_bound g q hm hq A R ρ a b ha hb
  obtain ⟨B,hB,hbase⟩ := hbaseInfo
  apply H4FiniteAssembly.smooth_bound_of_coordinate_bounds
    (F := positiveSpinors) (G := negativeSpinors) (V := C.positiveCore.Fiber) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (positiveTestOperator A g q hm R) B hB
  · intro s
    have hn := HermitianSectionH4.toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb s)
    exact (hbase s).trans (mul_le_mul_of_nonneg_left hn hB)
  · intro ji
    exact exists_positive_output_thirdJet_H4_bound (C := C) g q hm hq A R ρ a b ha hb ji.1 ji.2.1 ji.2.2.1 ji.2.2.2



include hq in
/-- The actual smooth negative Dirac operator is uniformly bounded from the
literal H4 norm to the literal H3 norm, for the supplied smooth A/R. -/
theorem exists_negative_smooth_H4_H3_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ ≤
        K * ‖HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
  have hbaseInfo := H3Dirac4.exists_negative_smooth_H3_H2_bound g q hm hq A R ρ a b ha hb
  obtain ⟨B,hB,hbase⟩ := hbaseInfo
  apply H4FiniteAssembly.smooth_bound_of_coordinate_bounds
    (F := negativeSpinors) (G := positiveSpinors) (V := C.negativeCore.Fiber) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (negativeTestOperator A g q hm R) B hB
  · intro s
    have hn := HermitianSectionH4.toH3_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb s)
    exact (hbase s).trans (mul_le_mul_of_nonneg_left hn hB)
  · intro ji
    exact exists_negative_output_thirdJet_H4_bound (C := C) g q hm hq A R ρ a b ha hb ji.1 ji.2.1 ji.2.2.1 ji.2.2.2


end IndexTheory.Index.Spin4.H4Dirac4
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.H4OperatorExtension
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionH1
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

private theorem dense_extension_with_diagram
    {S X Y Z : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : S →ₗ[ℂ] X) (f : S →ₗ[ℂ] Y) (hdense : DenseRange e)
    (J : Y →L[ℂ] Z) (Q : X →L[ℂ] Z)
    (hcomm : ∀ s, J (f s) = Q (e s))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ s, ‖f s‖ ≤ K * ‖e s‖) :
    ∃! D : X →L[ℂ] Y,
      (∀ s, D (e s) = f s) ∧ (∀ u, J (D u) = Q u) ∧ ‖D‖ ≤ K := by
  let D := f.extendOfNorm e
  have hD (s) : D (e s) = f s := LinearMap.extendOfNorm_eq hdense ⟨K, hbound⟩ s
  refine ⟨D, ⟨hD, ?_, LinearMap.opNorm_extendOfNorm_le hdense hK hbound⟩, ?_⟩
  · intro u
    apply isClosed_property hdense
      (isClosed_eq (J.continuous.comp D.continuous) Q.continuous)
    intro s
    exact (congrArg J (hD s)).trans (hcomm s)
  · intro Q' hQ'
    apply ContinuousLinearMap.ext
    intro u
    apply isClosed_property hdense (isClosed_eq Q'.continuous D.continuous)
    intro s
    exact (hQ'.1 s).trans (hD s).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
  {V W : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
  [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℂ (W x)] [∀ x, Module ℝ (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℂ G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I] [UnitaryAtlas G W]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hbV : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
  (hbW : ∀ j, tsupport (ρ j) ⊆ (trivializationAt G W (b j)).baseSet)

/-- A genuine smooth H4-to-H3 bound gives a unique bounded extension on the
literal H4 and old H3 carriers, agreeing with the existing H1-to-L2 map. -/
theorem exists_unique_completed_map [CompleteSpace G]
    (T : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
      SmoothL2 (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    (T₁ : H1 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
      L2Space (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    (hT₁ : ∀ s, T₁ (smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hbV s) =
      smoothEmbedding (F := G) (V := W) I (riemannianVolumeMeasure I M g) (T s))
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s, ‖HermitianSectionH3.smoothEmbeddingH3 (F := G) (V := W) I g ρ a b ha hbW (T s)‖ ≤
      K * ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s‖) :
    ∃! D₄ : HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
        HermitianSectionH3.H3 (F := G) (V := W) I g ρ a b ha hbW,
      (∀ s, D₄ (HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV s) =
        HermitianSectionH3.smoothEmbeddingH3 (F := G) (V := W) I g ρ a b ha hbW (T s)) ∧
      (∀ u, HermitianSectionH3.inclusion (F := G) (V := W) I g ρ a b ha hbW (D₄ u) =
        T₁ (HermitianSectionH4.toH1 (F := F) (V := V) I g ρ a b ha hbV u)) ∧
      ‖D₄‖ ≤ K := by
  have hExt := dense_extension_with_diagram
    (HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV)
    ((HermitianSectionH3.smoothEmbeddingH3 (F := G) (V := W) I g ρ a b ha hbW).comp T)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hbV)
    (HermitianSectionH3.inclusion (F := G) (V := W) I g ρ a b ha hbW)
    (T₁.comp (HermitianSectionH4.toH1 (F := F) (V := V) I g ρ a b ha hbV))
    (fun s =>
      (HermitianSectionH3.inclusion_smoothEmbedding (F := G) (V := W) I g ρ a b ha hbW (T s)).trans
        ((hT₁ s).symm.trans (congrArg T₁
          (HermitianSectionH4.toH1_smoothEmbedding (F := F) (V := V) I g ρ a b ha hbV s).symm)))
    hK hbound
  exact hExt

private theorem exists_nonneg_imp {P Q : ℝ → Prop}
    (h : ∃ K : ℝ, 0 ≤ K ∧ P K) (hPQ : ∀ K, 0 ≤ K → P K → Q K) :
    ∃ K : ℝ, 0 ≤ K ∧ Q K := by
  obtain ⟨K,hK,hP⟩ := h
  exact ⟨K,hK,hPQ K hK hP⟩

end IndexTheory.Index.H4OperatorExtension
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.H4Dirac4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 WeakDirac4
open FirstOrderGraphMollification ChartCoefficients4 ChartCoefficientExtension4
open WeakLocalization4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun i : Fin (Module.finrank ℝ E4) => EuclideanSpace.single i (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩



set_option backward.isDefEq.respectTransparency false in
include hq in
/-- A unique bounded complex extension on the literal original H4 and H3.
Its estimate is produced from geometry, and its L2 image is the unchanged H1 Dirac. -/
theorem exists_unique_positive_H4Dirac :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! D₄ :
      HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g,
        D₄ (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
          HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)) ∧
      (∀ u, HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (D₄ u) =
        H1Dirac4.positiveH1Dirac C A g q hm R ρ a b ha hb
          (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) ∧ ‖D₄‖ ≤ K := by
  apply H4OperatorExtension.exists_nonneg_imp
    (exists_positive_smooth_H4_H3_bound (C := C) g q hm hq A R ρ a b ha hb)
  intro K hK hB
  exact H4OperatorExtension.exists_unique_completed_map
    (F := positiveSpinors) (G := negativeSpinors)
    (V := C.positiveCore.Fiber) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (positiveTestOperator A g q hm R)
    (H1Dirac4.positiveH1Dirac C A g q hm R ρ a b ha hb)
    (fun s => H1Dirac4.positiveH1Dirac_smooth C A g q hm R ρ a b ha hb s) hK hB

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Any existing bounded H3 realization with its genuine smooth agreement
commutes with this H4 realization through the literal old projections. -/
theorem positive_H4_H3_realizations_commute
    (D₄ : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb →L[ℂ]
      HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD₄ : ∀ s : PositiveSmoothL2 C g,
      D₄ (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
        HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s))
    (D₃ : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb →L[ℂ]
      HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD₃ : ∀ s : PositiveSmoothL2 C g,
      D₃ (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s) =
        HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s))
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb) :
    HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (D₄ u) =
      D₃ (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) := by
  apply isClosed_property (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq ((HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).continuous.comp D₄.continuous)
      (D₃.continuous.comp (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).continuous))
  intro s
  have h₁ := congrArg
    (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD₄ s)
  have h₂ := HermitianSectionH3.toH2_smoothEmbedding
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
    (positiveTestOperator A g q hm R s)
  have h₃ := congrArg D₃ (HermitianSectionH4.toH3_smoothEmbedding
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s).symm
  exact h₁.trans (h₂.trans ((hD₃ s).symm.trans h₃))


set_option backward.isDefEq.respectTransparency false in
include hq in
/-- A unique bounded complex extension on the literal original H4 and H3.
Its estimate is produced from geometry, and its L2 image is the unchanged H1 Dirac. -/
theorem exists_unique_negative_H4Dirac :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! D₄ :
      HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g,
        D₄ (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
          HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)) ∧
      (∀ u, HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (D₄ u) =
        H1Dirac4.negativeH1Dirac C A g q hm R ρ a b ha hb
          (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) ∧ ‖D₄‖ ≤ K := by
  apply H4OperatorExtension.exists_nonneg_imp
    (exists_negative_smooth_H4_H3_bound (C := C) g q hm hq A R ρ a b ha hb)
  intro K hK hB
  exact H4OperatorExtension.exists_unique_completed_map
    (F := negativeSpinors) (G := positiveSpinors)
    (V := C.negativeCore.Fiber) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (negativeTestOperator A g q hm R)
    (H1Dirac4.negativeH1Dirac C A g q hm R ρ a b ha hb)
    (fun s => H1Dirac4.negativeH1Dirac_smooth C A g q hm R ρ a b ha hb s) hK hB

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Any existing bounded H3 realization with its genuine smooth agreement
commutes with this H4 realization through the literal old projections. -/
theorem negative_H4_H3_realizations_commute
    (D₄ : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb →L[ℂ]
      HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hD₄ : ∀ s : NegativeSmoothL2 C g,
      D₄ (HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
        HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s))
    (D₃ : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb →L[ℂ]
      HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hD₃ : ∀ s : NegativeSmoothL2 C g,
      D₃ (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s) =
        HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s))
    (u : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb) :
    HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (D₄ u) =
      D₃ (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) := by
  apply isClosed_property (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq ((HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).continuous.comp D₄.continuous)
      (D₃.continuous.comp (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).continuous))
  intro s
  have h₁ := congrArg
    (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hD₄ s)
  have h₂ := HermitianSectionH3.toH2_smoothEmbedding
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
    (negativeTestOperator A g q hm R s)
  have h₃ := congrArg D₃ (HermitianSectionH4.toH3_smoothEmbedding
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s).symm
  exact h₁.trans (h₂.trans ((hD₃ s).symm.trans h₃))

end IndexTheory.Index.Spin4.H4Dirac4

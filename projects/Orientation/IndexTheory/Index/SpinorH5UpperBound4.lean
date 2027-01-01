import IndexTheory.Index.SpinorH5Dirac4
import IndexTheory.Index.SpinorH4UpperRealization4
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.H5UpperAssembly
private theorem scalar_graph_norm_bound {T : Type*} [Fintype T]
    (x y : ℝ) (v : T → ℝ) (hy : 0 ≤ y)
    (hv : ∀ t, 0 ≤ v t) (heq : x^2 = y^2 + ∑ t, (v t)^2) :
    x ≤ y + ∑ t, v t := by
  have hs := Finset.sum_nonneg (fun t (_ : t ∈ Finset.univ) => hv t)
  have hs2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun t _ => hv t)
  nlinarith only [heq,hs2,hy,hs,mul_nonneg hy hs]

open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH3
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

private theorem smooth_H4_norm_le_H3_add_fourthJets
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ +
        ∑ ji, ‖(HermitianSectionH4.graphMap I g ρ a b ha hb s).snd ji‖ := by
  exact scalar_graph_norm_bound _ _ _ (norm_nonneg _)
    (fun _ => norm_nonneg _)
    (HermitianSectionH4.smoothEmbeddingH4_norm_sq I g ρ a b ha hb s)

end IndexTheory.Index.H5UpperAssembly

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.H5FiniteAssembly
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionH3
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
    (hbase : ∀ s, ‖smoothEmbeddingH3 (F := G) (V := W) I g ρ a b ha hbW (T s)‖ ≤
      B * ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hbV s‖)
    (hcoords : ∀ ji : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))),
      ∃ D : ℝ, 0 ≤ D ∧ ∀ s,
        ‖(HermitianSectionH4.graphMap (F := G) (V := W) I g ρ a b ha hbW (T s)).snd ji‖ ≤
          D * ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hbV s‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s,
      ‖HermitianSectionH4.smoothEmbeddingH4 (F := G) (V := W) I g ρ a b ha hbW (T s)‖ ≤
        K * ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hbV s‖ := by
  classical
  choose D hD hDb using hcoords
  refine ⟨B+∑ ji,D ji,add_nonneg hB (Finset.sum_nonneg fun ji _ => hD ji),?_⟩
  intro s
  have hrough := H5UpperAssembly.smooth_H4_norm_le_H3_add_fourthJets (F := G) (V := W)
    I g ρ a b ha hbW (T s)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ji _ => hDb ji s)
  have hh := hrough.trans (add_le_add (hbase s) hsum)
  have hscalar (x : ℝ) : B*x + (∑ ji,D ji*x) = (B+∑ ji,D ji)*x := by
    rw [add_mul,Finset.sum_mul]
  exact hh.trans_eq (hscalar _)
end IndexTheory.Index.H5FiniteAssembly
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H5Dirac4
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
literal H5 norm to the literal H4 norm, for the supplied smooth A/R. -/
theorem exists_positive_smooth_H5_H4_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖HermitianSectionH4.smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ ≤
        K * ‖HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
  have hbaseInfo := H4Dirac4.exists_positive_smooth_H4_H3_bound g q hm hq A R ρ a b ha hb
  obtain ⟨B,hB,hbase⟩ := hbaseInfo
  apply H5FiniteAssembly.smooth_bound_of_coordinate_bounds
    (F := positiveSpinors) (G := negativeSpinors) (V := C.positiveCore.Fiber) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (positiveTestOperator A g q hm R) B hB
  · intro s
    have hn := HermitianSectionH5.toH4_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb (HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb s)
    exact (hbase s).trans (mul_le_mul_of_nonneg_left hn hB)
  · intro ji
    exact exists_positive_output_fourthJet_H5_bound (C := C) g q hm hq A R ρ a b ha hb ji.1 ji.2.1 ji.2.2.1 ji.2.2.2.1 ji.2.2.2.2



include hq in
/-- The actual smooth negative Dirac operator is uniformly bounded from the
literal H5 norm to the literal H4 norm, for the supplied smooth A/R. -/
theorem exists_negative_smooth_H5_H4_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ ≤
        K * ‖HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
  have hbaseInfo := H4Dirac4.exists_negative_smooth_H4_H3_bound g q hm hq A R ρ a b ha hb
  obtain ⟨B,hB,hbase⟩ := hbaseInfo
  apply H5FiniteAssembly.smooth_bound_of_coordinate_bounds
    (F := negativeSpinors) (G := positiveSpinors) (V := C.negativeCore.Fiber) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (negativeTestOperator A g q hm R) B hB
  · intro s
    have hn := HermitianSectionH5.toH4_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb (HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb s)
    exact (hbase s).trans (mul_le_mul_of_nonneg_left hn hB)
  · intro ji
    exact exists_negative_output_fourthJet_H5_bound (C := C) g q hm hq A R ρ a b ha hb ji.1 ji.2.1 ji.2.2.1 ji.2.2.2.1 ji.2.2.2.2


end IndexTheory.Index.Spin4.H5Dirac4

import IndexTheory.Index.HermitianSectionH3
import IndexTheory.Index.HermitianSectionH2Rellich
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionDefiningH3Norm
private theorem scalar_graph_norm_bound {T : Type*} [Fintype T]
    (x y : ℝ) (v : T → ℝ) (hy : 0 ≤ y)
    (hv : ∀ t, 0 ≤ v t) (heq : x^2 = y^2 + ∑ t, (v t)^2) :
    x ≤ y + ∑ t, v t := by
  have hs := Finset.sum_nonneg (fun t (_ : t ∈ Finset.univ) => hv t)
  have hs2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun t _ => hv t)
  nlinarith only [heq, hs2, hy, hs, mul_nonneg hy hs]

open Bundle Filter Function MeasureTheory Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The unchanged actual H3 graph norm is controlled with constant one by
original L2 and every defining value/ordered derivative through order three.
All three graph levels use the SAME defining partition and base/bundle charts. -/
theorem smoothEmbeddingH3_norm_le_L2_add_definingJets
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ ≤
      ‖s‖ + ∑ ji, ‖(HermitianSectionH1.graphMap I g ρ a b ha hb s).snd ji‖ +
        ∑ ji, ‖(HermitianSectionH2.graphMap I g ρ a b ha hb s).snd ji‖ +
        ∑ ji, ‖(HermitianSectionH3.graphMap I g ρ a b ha hb s).snd ji‖ := by
  have h1 := HermitianSectionH2Rellich.smoothEmbeddingH1_norm_le_L2_add_chartJets
    (F := F) (V := V) I g ρ a b ha hb s
  have h2 := scalar_graph_norm_bound _ _ _ (norm_nonneg _)
    (fun _ => norm_nonneg _)
    (HermitianSectionH2.smoothEmbeddingH2_norm_sq (F := F) (V := V) I g ρ a b ha hb s)
  have h3 := scalar_graph_norm_bound _ _ _ (norm_nonneg _)
    (fun _ => norm_nonneg _)
    (HermitianSectionH3.smoothEmbeddingH3_norm_sq (F := F) (V := V) I g ρ a b ha hb s)
  exact h3.trans (add_le_add (h2.trans (add_le_add h1 (le_refl _))) (le_refl _))

end IndexTheory.Index.HermitianSectionDefiningH3Norm

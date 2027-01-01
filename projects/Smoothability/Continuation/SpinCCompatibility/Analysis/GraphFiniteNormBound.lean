import Continuation.SpinCCompatibility.GraphReverseEnergy

/-! # Finite chart values and partials controlled by the actual graph norm -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH1
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open scoped IndexTheory.Index.ComplexSmoothSections

section OriginalSections
open Bundle IndexTheory.Index HermitianSectionL2 IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section FiniteCharts
variable [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F]
private local instance graphReverseEnergyBorel : MeasurableSpace M := borel M
private local instance graphReverseEnergyBorelSpace : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]

variable (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

omit [SecondCountableTopology F] in
/-- One chart's value and partial norms are controlled by the unchanged full graph norm. -/
theorem chart_value_partials_norm_le_graph
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (j : J) :
    ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
      ∑ k : Fin (Module.finrank ℝ E),
        ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
          (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
      (1 + (Module.finrank ℝ E : ℝ)) * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  have hv : ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ ≤
      ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
    graph_coordinate_norm_le I g ρ a b ha hb s (j, none)
  have hd (k : Fin (Module.finrank ℝ E)) :
      ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
      ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
    graph_coordinate_norm_le I g ρ a b ha hb s (j, some k)
  calc
    _ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
        ∑ _k : Fin (Module.finrank ℝ E), ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
      add_le_add hv (Finset.sum_le_sum (fun k _ => hd k))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
end FiniteCharts
end OriginalSections
end IndexTheory.Index.HermitianSectionH1
end

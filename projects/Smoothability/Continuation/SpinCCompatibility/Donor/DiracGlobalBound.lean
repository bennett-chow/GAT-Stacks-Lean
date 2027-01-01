import Continuation.SpinCCompatibility.Donor.DiracCutoffBound
import Continuation.SpinCCompatibility.Analysis.GraphFiniteNormBound

/-! Selected donor declarations for the generic native H1 Dirac producer.
Exact revisions, source ranges and proof adaptations are in Evidence/donor-provenance.json. -/
noncomputable section
namespace IndexTheory.Index.Spin4.DiracChartEstimate4
open Bundle Filter Set Manifold DifferentialGeometry
open HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
open scoped IndexTheory.Index.ComplexSmoothSections
section LocalDiracL2
open MeasureTheory HermitianSectionL2 DifferentialGeometry.Integral.Measure
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The ORIGINAL positive smooth Dirac operator is bounded by the actual
finite-chart H1 graph norm, with one constant for every original section. -/
theorem exists_norm_positiveTestOperator_le_H1 {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖WeakDirac4.positiveTestOperator A g q hmatch R s‖ ≤
        B * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  classical
  choose B hB hbound using fun j =>
    exists_norm_positiveTestOperator_cutoff_le A g q hmatch R (a j) (b j) (ρ j) (ha j) (hb j)
  let N : ℝ := 1 + (Module.finrank ℝ E4 : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨∑ j, B j * N, Finset.sum_nonneg (fun j _ => mul_nonneg (hB j) hN), ?_⟩
  intro s
  have hsum : (∑ j, positiveCutoffSection g (ρ j) s) = s := by
    change (∑ j, ρ j • toSection I (riemannianVolumeMeasure I M g) s :
      ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) = toSection I _ s
    exact sum_partition_smul ρ (toSection I _ s)
  have hD : WeakDirac4.positiveTestOperator A g q hmatch R s =
      ∑ j, WeakDirac4.positiveTestOperator A g q hmatch R (positiveCutoffSection g (ρ j) s) := by
    rw [← map_sum, hsum]
  have hchart (j : J) :
      ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
        ∑ k : Fin (Module.finrank ℝ E4),
          ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
        N * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
    exact chart_value_partials_norm_le_graph I g ρ a b ha hb s j
  calc
    _ ≤ ∑ j, ‖WeakDirac4.positiveTestOperator A g q hmatch R (positiveCutoffSection g (ρ j) s)‖ :=
      (congrArg norm hD).le.trans (norm_sum_le _ _)
    _ ≤ ∑ j, (B j * N) * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (hbound j s).trans ((mul_le_mul_of_nonneg_left (hchart j) (hB j)).trans_eq
        (mul_assoc (B j) N _).symm)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- The ORIGINAL negative smooth Dirac operator is bounded by the actual
finite-chart H1 graph norm, with one constant for every original section. -/
theorem exists_norm_negativeTestOperator_le_H1 {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖WeakDirac4.negativeTestOperator A g q hmatch R s‖ ≤
        B * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  classical
  choose B hB hbound using fun j =>
    exists_norm_negativeTestOperator_cutoff_le A g q hmatch R (a j) (b j) (ρ j) (ha j) (hb j)
  let N : ℝ := 1 + (Module.finrank ℝ E4 : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨∑ j, B j * N, Finset.sum_nonneg (fun j _ => mul_nonneg (hB j) hN), ?_⟩
  intro s
  have hsum : (∑ j, negativeCutoffSection g (ρ j) s) = s := by
    change (∑ j, ρ j • toSection I (riemannianVolumeMeasure I M g) s :
      ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) = toSection I _ s
    exact sum_partition_smul ρ (toSection I _ s)
  have hD : WeakDirac4.negativeTestOperator A g q hmatch R s =
      ∑ j, WeakDirac4.negativeTestOperator A g q hmatch R (negativeCutoffSection g (ρ j) s) := by
    rw [← map_sum, hsum]
  have hchart (j : J) :
      ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
        ∑ k : Fin (Module.finrank ℝ E4),
          ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
        N * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
    exact chart_value_partials_norm_le_graph I g ρ a b ha hb s j
  calc
    _ ≤ ∑ j, ‖WeakDirac4.negativeTestOperator A g q hmatch R (negativeCutoffSection g (ρ j) s)‖ :=
      (congrArg norm hD).le.trans (norm_sum_le _ _)
    _ ≤ ∑ j, (B j * N) * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (hbound j s).trans ((mul_le_mul_of_nonneg_left (hchart j) (hB j)).trans_eq
        (mul_assoc (B j) N _).symm)
    _ = _ := (Finset.sum_mul _ _ _).symm

end LocalDiracL2
end IndexTheory.Index.Spin4.DiracChartEstimate4

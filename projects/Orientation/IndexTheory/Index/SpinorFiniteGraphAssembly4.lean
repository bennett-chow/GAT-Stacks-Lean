import IndexTheory.Index.SpinorWeakLocalization4

/-!
# Finite assembly of original smooth Dirac graph approximants

Actual local smooth graph approximants assemble by finite sums. Their local
existence is an explicit remaining premise; no graph-density conclusion is
assumed globally and no completion or operator is replaced.
-/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.FiniteGraphAssembly4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianScalarMultiplier WeakDirac4
open VariationWeitzenbock4 VariationCompact4 CliffordCurrent4 BundleDiracComposition4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))


variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open WeakLocalization4
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
variable (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)

set_option backward.isDefEq.respectTransparency false in
/-- Finite partition assembly on the ORIGINAL smooth-section spaces. The local
approximation premise remains explicit; the actual Clifford correction terms
cancel by the proved original weak-graph partition identity. -/
theorem positive_graph_approximation_of_local
    {J : Type*} [Fintype J] (ρ : J → M → ℝ)
    (hρ : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ j)) (hsum : ∀ x, ∑ j, ρ j x = 1)
    (u : PositiveL2Space C g) (f : NegativeL2Space C g)
    (huf : (u,f) ∈ plusTransposeGraph A g q hm R)
    (hloc : ∀ j, ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop
        (𝓝 (multiplierL2 I (riemannianVolumeMeasure I M g) (hρ j) u)) ∧
      Tendsto (fun n => negativeSmoothEmbedding C g (positiveTestOperator A g q hm R (s n))) atTop
        (𝓝 (multiplierL2 I (riemannianVolumeMeasure I M g) (hρ j) f +
          positiveCutoffSymbolL2 g q hm hq (hρ j) u))) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => negativeSmoothEmbedding C g (positiveTestOperator A g q hm R (s n)))
        atTop (𝓝 f) := by
  classical
  choose s hs hD using hloc
  refine ⟨fun n => ∑ j, s j n, ?_, ?_⟩
  · have hh := tendsto_finsetSum Finset.univ (fun j _ => hs j)
    rw [sum_multiplierL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) ρ hρ hsum u] at hh
    simpa only [map_sum] using hh
  · have hh := tendsto_finsetSum Finset.univ (fun j _ => hD j)
    rw [plusTransposeGraph_partition_sum g q hm hq A R ρ hρ hsum u f huf] at hh
    simpa only [map_sum] using hh

set_option backward.isDefEq.respectTransparency false in
/-- Finite partition assembly on the ORIGINAL smooth-section spaces. The local
approximation premise remains explicit; the actual Clifford correction terms
cancel by the proved original weak-graph partition identity. -/
theorem negative_graph_approximation_of_local
    {J : Type*} [Fintype J] (ρ : J → M → ℝ)
    (hρ : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ j)) (hsum : ∀ x, ∑ j, ρ j x = 1)
    (u : NegativeL2Space C g) (f : PositiveL2Space C g)
    (huf : (u,f) ∈ minusTransposeGraph A g q hm R)
    (hloc : ∀ j, ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop
        (𝓝 (multiplierL2 I (riemannianVolumeMeasure I M g) (hρ j) u)) ∧
      Tendsto (fun n => positiveSmoothEmbedding C g (negativeTestOperator A g q hm R (s n))) atTop
        (𝓝 (multiplierL2 I (riemannianVolumeMeasure I M g) (hρ j) f +
          negativeCutoffSymbolL2 g q hm hq (hρ j) u))) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => positiveSmoothEmbedding C g (negativeTestOperator A g q hm R (s n)))
        atTop (𝓝 f) := by
  classical
  choose s hs hD using hloc
  refine ⟨fun n => ∑ j, s j n, ?_, ?_⟩
  · have hh := tendsto_finsetSum Finset.univ (fun j _ => hs j)
    rw [sum_multiplierL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) ρ hρ hsum u] at hh
    simpa only [map_sum] using hh
  · have hh := tendsto_finsetSum Finset.univ (fun j _ => hD j)
    rw [minusTransposeGraph_partition_sum g q hm hq A R ρ hρ hsum u f huf] at hh
    simpa only [map_sum] using hh

end IndexTheory.Index.Spin4.FiniteGraphAssembly4

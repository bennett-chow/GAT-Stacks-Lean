import IndexTheory.Index.SpinorLocalReferenceGraphApproximation4
import IndexTheory.Index.SpinorPositiveLocalReferenceGraphApproximation4
import IndexTheory.Index.SpinorFiniteGraphAssembly4
import IndexTheory.Index.SpinorGeometricFredholm4

/-! Genuine both-chirality reference graph approximation and actual positive Fredholm
index, on the original smooth/H1/L2 carriers. No approximation, weak regularity,
elliptic estimate, or numerical index formula is supplied as a hypothesis. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.ReferenceGraphApproximation4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianScalarMultiplier
open ChartCoefficients4 ChartCoefficientExtension4 ChartWeightedDistribution4
open ChartCutoffCompatibility4 ChartFormalTranspose4 FirstOrderGraphMollification
open WeightedFirstOrderDistribution CoefficientExtension BundleDiracComposition4 WeakDirac4
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance realPositive : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
private local instance realNegative : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open LocalReferenceAssembly4 PositiveReferenceAssembly4 FiniteGraphAssembly4 GeometricFredholm4 H1Dirac4 VariationWeitzenbock4
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

include ρ a b ha hb in
set_option backward.isDefEq.respectTransparency false in
/-- Every actual negative reference weak graph pair has a smooth graph sequence
in the ORIGINAL bundle spaces. All local approximation data are constructed. -/
theorem negative_reference_graph_approximation_of_partition
    (u : NegativeL2Space C g) (f : PositiveL2Space C g)
    (huf : (u,f) ∈ minusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => positiveSmoothEmbedding C g (negativeTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  have hsum (x : M) : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  apply negative_graph_approximation_of_local g q hm hq (geometricForms g q hm hq)
    (geometricForms_regularity g q hm hq) (fun j => ρ j) (fun j => (ρ j).contMDiff) hsum u f huf
  intro j
  exact negative_reference_localized_graph_approximation g q hm hq (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) u f huf

set_option backward.isDefEq.respectTransparency false in
/-- The genuine compact manifold cover constructs all partition data; the
original weak-pair graph approximation requires no supplied cover or estimate. -/
theorem negative_reference_graph_approximation
    (u : NegativeL2Space C g) (f : PositiveL2Space C g)
    (huf : (u,f) ∈ minusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => positiveSmoothEmbedding C g (negativeTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  obtain ⟨J, hJ, ρ, c, ha, hb⟩ :=
    HermitianSectionChartCover.exists_finite_chart_partition
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I
  let := hJ
  exact negative_reference_graph_approximation_of_partition g q hm hq ρ c c ha hb u f huf

include ρ a b ha hb in
set_option backward.isDefEq.respectTransparency false in
/-- Every actual positive reference weak graph pair has a smooth graph sequence
in the ORIGINAL bundle spaces. All local approximation data are constructed. -/
theorem positive_reference_graph_approximation_of_partition
    (u : PositiveL2Space C g) (f : NegativeL2Space C g)
    (huf : (u,f) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => negativeSmoothEmbedding C g (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  have hsum (x : M) : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  apply positive_graph_approximation_of_local g q hm hq (geometricForms g q hm hq)
    (geometricForms_regularity g q hm hq) (fun j => ρ j) (fun j => (ρ j).contMDiff) hsum u f huf
  intro j
  exact positive_reference_localized_graph_approximation g q hm hq (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) u f huf

set_option backward.isDefEq.respectTransparency false in
/-- The genuine compact manifold cover constructs all partition data; the
original weak-pair graph approximation requires no supplied cover or estimate. -/
theorem positive_reference_graph_approximation
    (u : PositiveL2Space C g) (f : NegativeL2Space C g)
    (huf : (u,f) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => negativeSmoothEmbedding C g (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  obtain ⟨J, hJ, ρ, c, ha, hb⟩ :=
    HermitianSectionChartCover.exists_finite_chart_partition
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I
  let := hJ
  exact positive_reference_graph_approximation_of_partition g q hm hq ρ c c ha hb u f huf

set_option backward.isDefEq.respectTransparency false in
/-- Actual reference Dplus is Fredholm, with its genuine complex index given
by the actual chiral kernel difference. No analytic approximation premise. -/
theorem reference_fredholm_and_index
    : let Dp := positiveH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb
      let Dm := negativeH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb
      ContinuousLinearMap.IsFredholm Dp ∧
        Dp.toLinearMap.index = (Module.finrank ℂ Dp.ker : ℤ) - (Module.finrank ℂ Dm.ker : ℤ) := by
  apply reference_fredholm_and_index_of_weak_kernel_approx C g q hm ρ a b ha hb hq
  intro y hy
  exact negative_reference_graph_approximation g q hm hq y 0 hy


set_option backward.isDefEq.respectTransparency false in
/-- Every fixed smooth determinant variation has the SAME actual analytic
index as the reference positive Dirac, without a numerical index theorem. -/
theorem all_smooth_variations_fredholm_same_index
    : ∀ β : SmoothRealOneForm (I := I) (M := M),
      let D0 := positiveH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb
      let Dβ := positiveH1Dirac C (VariationWeitzenbock4.perturbedGeometricForms g q hm hq β) g q hm
        (VariationWeitzenbock4.perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
      ContinuousLinearMap.IsFredholm Dβ ∧ Dβ.toLinearMap.index = D0.toLinearMap.index := by
  apply GeometricFredholm4.all_smooth_variations_fredholm_same_index C g q hm ρ a b ha hb hq
  intro y hy
  exact negative_reference_graph_approximation g q hm hq y 0 hy

end IndexTheory.Index.Spin4.ReferenceGraphApproximation4

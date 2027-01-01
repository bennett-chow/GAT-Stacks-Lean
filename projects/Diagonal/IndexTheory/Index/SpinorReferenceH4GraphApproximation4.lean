import IndexTheory.Index.SpinorReferenceH4PositiveChartComposition4
import IndexTheory.Index.SpinorReferenceH4NegativeChartComposition4
import IndexTheory.Index.SpinorReferenceH4SupportedLocalization4
import IndexTheory.Index.FiniteH4GraphAssembly
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.ReferenceH4GraphApproximation4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH4 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1ChartDerivatives4 H2ChartDerivatives4 H4ChartDerivatives4 WeightedH4Preparation4 ChartH4GraphReconstruction4
open ReferenceH4SupportedLocalization4 ReferenceH4ChartComposition4 FiniteH4GraphAssembly4
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ))
private theorem localized_graph_join {P Q : Type*} (A B C D R : P → Q → Prop)
    (hp : ∃ p q, A p q ∧ B p q ∧ C p q ∧ D p q)
    (hr : ∀ p q, C p q → D p q → R p q) :
    ∃ p q, A p q ∧ B p q ∧ R p q := by
  obtain ⟨p,q,hA,hB,hC,hD⟩ := hp
  exact ⟨p,q,hA,hB,hr p q hC hD⟩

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
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open HermitianScalarMultiplier WeakLocalization4

/-- Construct the localized original H4 sequence by applying the accepted on-chart producer to the actual supported pair. -/
theorem positive_reference_localized_h4_graph_approximation
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (u : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u, HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (fχ : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) ∧
      HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) +
          positiveCutoffSymbolL2 g q hm hq hχ (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) ∧
      ∃ s : ℕ → PositiveSmoothL2 C g,
        Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 uχ) ∧
        Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator
          (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
            atTop (𝓝 fχ) := by
  exact localized_graph_join _ _ _ _ _
    (exists_positive_supported_localized_H4_pair (C := C)
      g q hm hq ρ a b ha hb c d hχ hχc hχd u f huf)
    (fun uχ fχ hlocal hs => by
      obtain ⟨η,hc,hd,K,Ω,hK,hΩ,hKΩ,hΩdom,hone,hu,hf,huK,hfK⟩ := hs
      exact positive_reference_h4_graph_approximation_on_chart (C := C)
        g q hm hq ρ a b ha hb c d η hc hd hK hΩ hKΩ hΩdom hone
        uχ fχ hu hf huK hfK hlocal)

/-- Construct the localized original H4 sequence by applying the accepted on-chart producer to the actual supported pair. -/
theorem negative_reference_localized_h4_graph_approximation
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (u : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u, HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (fχ : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) ∧
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) +
          negativeCutoffSymbolL2 g q hm hq hχ (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) ∧
      ∃ s : ℕ → NegativeSmoothL2 C g,
        Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 uχ) ∧
        Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator
          (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
            atTop (𝓝 fχ) := by
  exact localized_graph_join _ _ _ _ _
    (exists_negative_supported_localized_H4_pair (C := C)
      g q hm hq ρ a b ha hb c d hχ hχc hχd u f huf)
    (fun uχ fχ hlocal hs => by
      obtain ⟨η,hc,hd,K,Ω,hK,hΩ,hKΩ,hΩdom,hone,hu,hf,huK,hfK⟩ := hs
      exact negative_reference_h4_graph_approximation_on_chart (C := C)
        g q hm hq ρ a b ha hb c d η hc hd hK hΩ hKΩ hΩdom hone
        uχ fχ hu hf huK hfK hlocal)

/-- Every reference weak pair with BOTH entries in the unchanged original
H4 spaces admits a single original smooth graph sequence converging in H4 on
both sides. Local H4 membership, supports, weak jets and all approximants are
constructed; the actual partition cancels every Clifford correction. -/
theorem positive_reference_h4_graph_approximation
    (u : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u, HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  apply positive_finite_H4_graph_assembly g q hm hq ρ a b ha hb u f huf
  intro j
  exact positive_reference_localized_h4_graph_approximation g q hm hq ρ a b ha hb
    (a j) (b j) (ρ j).contMDiff (ha j) (hb j) u f huf

/-- Every reference weak pair with BOTH entries in the unchanged original
H4 spaces admits a single original smooth graph sequence converging in H4 on
both sides. Local H4 membership, supports, weak jets and all approximants are
constructed; the actual partition cancels every Clifford correction. -/
theorem negative_reference_h4_graph_approximation
    (u : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u, HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  apply negative_finite_H4_graph_assembly g q hm hq ρ a b ha hb u f huf
  intro j
  exact negative_reference_localized_h4_graph_approximation g q hm hq ρ a b ha hb
    (a j) (b j) (ρ j).contMDiff (ha j) (hb j) u f huf

end IndexTheory.Index.Spin4.ReferenceH4GraphApproximation4

#lint- only unusedArguments simpNF synTaut

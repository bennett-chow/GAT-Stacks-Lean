import IndexTheory.Index.SpinorZeroOrderH2Bound4
import IndexTheory.Index.SpinorChartCutoffCompatibility4
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.ReferenceH2Localization4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH2 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4
open BundleDiracComposition4
open ZeroOrderH2Four WeakLocalization4 CutoffSupport4 HermitianScalarMultiplier ChartCutoffCompatibility4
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
private theorem tendsto_linear_finite_sum
    {X Y N : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype N]
    (T : X →ₗ[ℂ] Y) (s : N → ℕ → X) (v : N → Y) (u : Y)
    (hs : ∀ j, Tendsto (fun n => T (s j n)) atTop (𝓝 (v j)))
    (hu : ∑ j, v j = u) :
    Tendsto (fun n => T (∑ j, s j n)) atTop (𝓝 u) := by
  have hh := tendsto_finsetSum Finset.univ (fun j _ => hs j)
  rw [hu] at hh
  simpa only [map_sum] using hh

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

/-- Actual smooth scalar and Clifford multipliers construct BOTH localized
entries in the SAME minimal H2 carriers. Their original L2 diagrams give the
actual localized weak Dirac equation; no higher-domain assertion is assumed. -/
theorem exists_positive_localized_H2_pair
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (u : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH2.inclusion I g ρ a b ha hb u,
      HermitianSectionH2.inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (fχ : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
      HermitianSectionH2.inclusion I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ
          (HermitianSectionH2.inclusion I g ρ a b ha hb u) ∧
      HermitianSectionH2.inclusion I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ
          (HermitianSectionH2.inclusion I g ρ a b ha hb f) +
        positiveCutoffSymbolL2 g q hm hq hχ (HermitianSectionH2.inclusion I g ρ a b ha hb u) ∧
      (HermitianSectionH2.inclusion I g ρ a b ha hb uχ,
        HermitianSectionH2.inclusion I g ρ a b ha hb fχ) ∈
        plusTransposeGraph (geometricForms g q hm hq) g q hm
          (geometricForms_regularity g q hm hq) := by
  have hT := exists_unique_positiveScalarH2 (C := C) g q hm hq ρ a b ha hb hχ
  have hS := exists_unique_negativeScalarH2 (C := C) g q hm hq ρ a b ha hb hχ
  have hB := exists_unique_positiveCutoffSymbolH2 (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨_,_,T,⟨_,_,hTi,_⟩,_⟩ := hT
  obtain ⟨_,_,S,⟨_,_,hSi,_⟩,_⟩ := hS
  obtain ⟨_,_,B,⟨_,_,hBi,_⟩,_⟩ := hB
  let uχ := T u
  let fχ := S f + B u
  have hui : HermitianSectionH2.inclusion I g ρ a b ha hb uχ =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ
        (HermitianSectionH2.inclusion I g ρ a b ha hb u) := hTi u
  have hfi : HermitianSectionH2.inclusion I g ρ a b ha hb fχ =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ
        (HermitianSectionH2.inclusion I g ρ a b ha hb f) +
      positiveCutoffSymbolL2 g q hm hq hχ (HermitianSectionH2.inclusion I g ρ a b ha hb u) :=
    ((HermitianSectionH2.inclusion I g ρ a b ha hb).map_add (S f) (B u)).trans
      (congrArg₂ (· + ·) (hSi f) (hBi u))
  refine ⟨uχ,fχ,hui,hfi,?_⟩
  rw [hui,hfi]
  exact plusTransposeGraph_cutoff g q hm hq hχ (geometricForms g q hm hq)
    (geometricForms_regularity g q hm hq) _ _ huf

/-- Actual smooth scalar and Clifford multipliers construct BOTH localized
entries in the SAME minimal H2 carriers. Their original L2 diagrams give the
actual localized weak Dirac equation; no higher-domain assertion is assumed. -/
theorem exists_negative_localized_H2_pair
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (u : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH2.inclusion I g ρ a b ha hb u,
      HermitianSectionH2.inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (fχ : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      HermitianSectionH2.inclusion I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ
          (HermitianSectionH2.inclusion I g ρ a b ha hb u) ∧
      HermitianSectionH2.inclusion I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ
          (HermitianSectionH2.inclusion I g ρ a b ha hb f) +
        negativeCutoffSymbolL2 g q hm hq hχ (HermitianSectionH2.inclusion I g ρ a b ha hb u) ∧
      (HermitianSectionH2.inclusion I g ρ a b ha hb uχ,
        HermitianSectionH2.inclusion I g ρ a b ha hb fχ) ∈
        minusTransposeGraph (geometricForms g q hm hq) g q hm
          (geometricForms_regularity g q hm hq) := by
  have hT := exists_unique_negativeScalarH2 (C := C) g q hm hq ρ a b ha hb hχ
  have hS := exists_unique_positiveScalarH2 (C := C) g q hm hq ρ a b ha hb hχ
  have hB := exists_unique_negativeCutoffSymbolH2 (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨_,_,T,⟨_,_,hTi,_⟩,_⟩ := hT
  obtain ⟨_,_,S,⟨_,_,hSi,_⟩,_⟩ := hS
  obtain ⟨_,_,B,⟨_,_,hBi,_⟩,_⟩ := hB
  let uχ := T u
  let fχ := S f + B u
  have hui : HermitianSectionH2.inclusion I g ρ a b ha hb uχ =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ
        (HermitianSectionH2.inclusion I g ρ a b ha hb u) := hTi u
  have hfi : HermitianSectionH2.inclusion I g ρ a b ha hb fχ =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ
        (HermitianSectionH2.inclusion I g ρ a b ha hb f) +
      negativeCutoffSymbolL2 g q hm hq hχ (HermitianSectionH2.inclusion I g ρ a b ha hb u) :=
    ((HermitianSectionH2.inclusion I g ρ a b ha hb).map_add (S f) (B u)).trans
      (congrArg₂ (· + ·) (hSi f) (hBi u))
  refine ⟨uχ,fχ,hui,hfi,?_⟩
  rw [hui,hfi]
  exact minusTransposeGraph_cutoff g q hm hq hχ (geometricForms g q hm hq)
    (geometricForms_regularity g q hm hq) _ _ huf

/-- Genuine finite-partition assembly in the unchanged H2 spaces. The
local approximation data are explicit intermediate inputs; the final reference
producer constructs them. The actual Clifford corrections cancel in original L2,
and faithful inclusion identifies the original H2 sums. -/
theorem positive_finite_H2_graph_assembly
    (u : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH2.inclusion I g ρ a b ha hb u,
      HermitianSectionH2.inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq))
    (hloc : ∀ j : J,
      ∃ (uj : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
        (fj : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
        HermitianSectionH2.inclusion I g ρ a b ha hb uj =
          multiplierL2 I (riemannianVolumeMeasure I M g) (ρ j).contMDiff
            (HermitianSectionH2.inclusion I g ρ a b ha hb u) ∧
        HermitianSectionH2.inclusion I g ρ a b ha hb fj =
          multiplierL2 I (riemannianVolumeMeasure I M g) (ρ j).contMDiff
            (HermitianSectionH2.inclusion I g ρ a b ha hb f) +
          positiveCutoffSymbolL2 g q hm hq (ρ j).contMDiff
            (HermitianSectionH2.inclusion I g ρ a b ha hb u) ∧
        ∃ s : ℕ → PositiveSmoothL2 C g,
          Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 uj) ∧
          Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator
            (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
              atTop (𝓝 fj)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  classical
  have hsum (x : M) : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  choose uj fj hui hfi s hs hDs using hloc
  have hsu : ∑ j, uj j = u := by
    apply HermitianSectionH2.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb
    rw [map_sum]
    simp_rw [hui]
    exact sum_multiplierL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I
      (riemannianVolumeMeasure I M g) (fun j => ρ j) (fun j => (ρ j).contMDiff) hsum _
  have hsf : ∑ j, fj j = f := by
    apply HermitianSectionH2.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb
    rw [map_sum]
    simp_rw [hfi]
    exact plusTransposeGraph_partition_sum g q hm hq (geometricForms g q hm hq)
      (geometricForms_regularity g q hm hq) (fun j => ρ j) (fun j => (ρ j).contMDiff)
      hsum _ _ huf
  refine ⟨fun n => ∑ j, s j n,?_,?_⟩
  · exact tendsto_linear_finite_sum
      (smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      s uj u hs hsu
  · exact tendsto_linear_finite_sum
      ((smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).comp
        (positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)))
      s fj f hDs hsf

/-- Genuine finite-partition assembly in the unchanged H2 spaces. The
local approximation data are explicit intermediate inputs; the final reference
producer constructs them. The actual Clifford corrections cancel in original L2,
and faithful inclusion identifies the original H2 sums. -/
theorem negative_finite_H2_graph_assembly
    (u : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH2.inclusion I g ρ a b ha hb u,
      HermitianSectionH2.inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq))
    (hloc : ∀ j : J,
      ∃ (uj : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
        (fj : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
        HermitianSectionH2.inclusion I g ρ a b ha hb uj =
          multiplierL2 I (riemannianVolumeMeasure I M g) (ρ j).contMDiff
            (HermitianSectionH2.inclusion I g ρ a b ha hb u) ∧
        HermitianSectionH2.inclusion I g ρ a b ha hb fj =
          multiplierL2 I (riemannianVolumeMeasure I M g) (ρ j).contMDiff
            (HermitianSectionH2.inclusion I g ρ a b ha hb f) +
          negativeCutoffSymbolL2 g q hm hq (ρ j).contMDiff
            (HermitianSectionH2.inclusion I g ρ a b ha hb u) ∧
        ∃ s : ℕ → NegativeSmoothL2 C g,
          Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 uj) ∧
          Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator
            (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
              atTop (𝓝 fj)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (negativeTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  classical
  have hsum (x : M) : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  choose uj fj hui hfi s hs hDs using hloc
  have hsu : ∑ j, uj j = u := by
    apply HermitianSectionH2.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb
    rw [map_sum]
    simp_rw [hui]
    exact sum_multiplierL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I
      (riemannianVolumeMeasure I M g) (fun j => ρ j) (fun j => (ρ j).contMDiff) hsum _
  have hsf : ∑ j, fj j = f := by
    apply HermitianSectionH2.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb
    rw [map_sum]
    simp_rw [hfi]
    exact minusTransposeGraph_partition_sum g q hm hq (geometricForms g q hm hq)
      (geometricForms_regularity g q hm hq) (fun j => ρ j) (fun j => (ρ j).contMDiff)
      hsum _ _ huf
  refine ⟨fun n => ∑ j, s j n,?_,?_⟩
  · exact tendsto_linear_finite_sum
      (smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      s uj u hs hsu
  · exact tendsto_linear_finite_sum
      ((smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).comp
        (negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)))
      s fj f hDs hsf

end IndexTheory.Index.Spin4.ReferenceH2Localization4
#lint- only unusedArguments simpNF synTaut

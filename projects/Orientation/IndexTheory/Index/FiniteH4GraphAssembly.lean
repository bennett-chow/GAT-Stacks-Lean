import IndexTheory.Index.FiniteFunctionAssembly
import IndexTheory.Index.HermitianSectionH4
import IndexTheory.Index.SpinorWeakLocalization4

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.FiniteH4GraphAssembly4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH4 WeakDirac4
open BundleDiracComposition4 WeakLocalization4 HermitianScalarMultiplier
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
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

/-- Finite assembly from actual original-L2 local identities and one supplied
local graph sequence per defining partition index. No higher realization is used. -/
theorem positive_finite_H4_graph_assembly
    (u : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u,
      HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq))
    (hloc : ∀ j : J,
      ∃ (uj : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
        (fj : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
        HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb uj =
          multiplierL2 I (riemannianVolumeMeasure I M g) (ρ j).contMDiff
            (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) ∧
        HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb fj =
          multiplierL2 I (riemannianVolumeMeasure I M g) (ρ j).contMDiff
            (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) +
          positiveCutoffSymbolL2 g q hm hq (ρ j).contMDiff
            (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) ∧
        ∃ s : ℕ → PositiveSmoothL2 C g,
          Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 uj) ∧
          Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator
            (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
              atTop (𝓝 fj)) :
    ∃ s : ℕ → PositiveSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  classical
  let ip := HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let iq := HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let e := smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let e' := smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let D := positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
  have hsum (x : M) : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  choose uj fj hui hfi s hs hDs using hloc
  have hsu : ∑ j, uj j = u := by
    exact FiniteFunctionAssembly.sum_eq_of_injective ip
      (HermitianSectionH4.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (fun v => map_sum ip v Finset.univ) uj _ u hui
      (sum_multiplierL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I
        (riemannianVolumeMeasure I M g) (fun j => ρ j) (fun j => (ρ j).contMDiff) hsum _)
  have hsf : ∑ j, fj j = f := by
    exact FiniteFunctionAssembly.sum_eq_of_injective iq
      (HermitianSectionH4.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (fun v => map_sum iq v Finset.univ) fj _ f hfi
      (plusTransposeGraph_partition_sum g q hm hq (geometricForms g q hm hq)
        (geometricForms_regularity g q hm hq) (fun j => ρ j) (fun j => (ρ j).contMDiff)
        hsum _ _ huf)
  have he (v : J → PositiveSmoothL2 C g) : e (∑ j, v j) = ∑ j, e (v j) :=
    map_sum e v Finset.univ
  have hd (v : J → PositiveSmoothL2 C g) : e' (D (∑ j, v j)) = ∑ j, e' (D (v j)) :=
    (congrArg e' (map_sum D v Finset.univ)).trans (map_sum e' (fun j => D (v j)) Finset.univ)
  exact FiniteFunctionAssembly.exists_graph_sequence e (fun t => e' (D t)) he hd s uj fj u f hs hDs hsu hsf

/-- Finite assembly from actual original-L2 local identities and one supplied
local graph sequence per defining partition index. No higher realization is used. -/
theorem negative_finite_H4_graph_assembly
    (u : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u,
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq))
    (hloc : ∀ j : J,
      ∃ (uj : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
        (fj : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
        HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb uj =
          multiplierL2 I (riemannianVolumeMeasure I M g) (ρ j).contMDiff
            (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) ∧
        HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb fj =
          multiplierL2 I (riemannianVolumeMeasure I M g) (ρ j).contMDiff
            (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) +
          negativeCutoffSymbolL2 g q hm hq (ρ j).contMDiff
            (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) ∧
        ∃ s : ℕ → NegativeSmoothL2 C g,
          Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 uj) ∧
          Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator
            (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
              atTop (𝓝 fj)) :
    ∃ s : ℕ → NegativeSmoothL2 C g,
      Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator
        (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) (s n)))
          atTop (𝓝 f) := by
  classical
  let ip := HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let iq := HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let e := smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let e' := smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let D := negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
  have hsum (x : M) : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  choose uj fj hui hfi s hs hDs using hloc
  have hsu : ∑ j, uj j = u := by
    exact FiniteFunctionAssembly.sum_eq_of_injective ip
      (HermitianSectionH4.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (fun v => map_sum ip v Finset.univ) uj _ u hui
      (sum_multiplierL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I
        (riemannianVolumeMeasure I M g) (fun j => ρ j) (fun j => (ρ j).contMDiff) hsum _)
  have hsf : ∑ j, fj j = f := by
    exact FiniteFunctionAssembly.sum_eq_of_injective iq
      (HermitianSectionH4.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (fun v => map_sum iq v Finset.univ) fj _ f hfi
      (minusTransposeGraph_partition_sum g q hm hq (geometricForms g q hm hq)
        (geometricForms_regularity g q hm hq) (fun j => ρ j) (fun j => (ρ j).contMDiff)
        hsum _ _ huf)
  have he (v : J → NegativeSmoothL2 C g) : e (∑ j, v j) = ∑ j, e (v j) :=
    map_sum e v Finset.univ
  have hd (v : J → NegativeSmoothL2 C g) : e' (D (∑ j, v j)) = ∑ j, e' (D (v j)) :=
    (congrArg e' (map_sum D v Finset.univ)).trans (map_sum e' (fun j => D (v j)) Finset.univ)
  exact FiniteFunctionAssembly.exists_graph_sequence e (fun t => e' (D t)) he hd s uj fj u f hs hDs hsu hsf

end IndexTheory.Index.Spin4.FiniteH4GraphAssembly4

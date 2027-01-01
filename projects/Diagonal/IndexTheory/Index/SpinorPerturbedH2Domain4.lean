import IndexTheory.Index.SpinorReferenceH2Domain4
import IndexTheory.Index.SpinorPerturbedH1Domain4
import IndexTheory.Index.SpinorZeroOrderH1Bound4
import IndexTheory.Index.SpinorPerturbedPeetre4

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.PerturbedH2Domain4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1Dirac4 ReferenceH2Domain4 PerturbedH1Domain4 ZeroOrderH1Four VariationCompact4
open VariationWeitzenbock4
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
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (β : SmoothRealOneForm (I := I) (M := M))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩



set_option maxHeartbeats 16000000 in
private theorem exists_positiveVariationH1_commuting :
    ∃ T : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      ∀ u, inclusion I g ρ a b ha hb (T u) =
        positiveVariationL2 g q hm hq β (inclusion I g ρ a b ha hb u) := by
  have hVar := exists_unique_positiveVariationH1 (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,hT⟩ := hVar
  obtain ⟨T,hT,_⟩ := hT
  exact ⟨T,hT.2.1⟩

set_option maxHeartbeats 16000000 in
private theorem exists_negativeVariationH1_commuting :
    ∃ T : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      ∀ u, inclusion I g ρ a b ha hb (T u) =
        negativeVariationL2 g q hm hq β (inclusion I g ρ a b ha hb u) := by
  have hVar := exists_unique_negativeVariationH1 (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,hT⟩ := hVar
  obtain ⟨T,hT,_⟩ := hT
  exact ⟨T,hT.2.1⟩

set_option maxHeartbeats 16000000 in
/-- Every fixed genuine smooth determinant perturbation has the same actual
minimal H2 regularity for original-H1 right-hand sides. The completed H1
variation is constructed from the genuine moving-frame multiplier. -/
theorem exists_unique_positive_perturbedH2_lift
    (u : PositiveL2Space C g)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (u,inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β)) :
    ∃! v : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f := by
  obtain ⟨u1,hui,huD⟩ := (mem_perturbed_positive_graph_iff_H1 (C := C) g q hm hq β ρ a b ha hb
    u (inclusion I g ρ a b ha hb f)).mp huf
  have hVar := exists_positiveVariationH1_commuting (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨T,hTi⟩ := hVar
  let f0 := f - T u1
  have hf0 : inclusion I g ρ a b ha hb f0 =
      inclusion I g ρ a b ha hb f - positiveVariationL2 g q hm hq β u := by
    exact ((inclusion I g ρ a b ha hb).map_sub f (T u1)).trans
      (congrArg₂ (· - ·) rfl ((hTi u1).trans (congrArg (positiveVariationL2 g q hm hq β) hui)))
  have href := (mem_perturbed_plus_iff_reference g q hm hq β u
    (inclusion I g ρ a b ha hb f)).mp huf
  rw [← hf0] at href
  have hHigher := exists_unique_positive_referenceH2_lift (C := C) g q hm hq ρ a b ha hb u f0 href
  obtain ⟨v,⟨hvi,_⟩,_⟩ := hHigher
  have hv1 : HermitianSectionH2.toH1 I g ρ a b ha hb v = u1 := by
    apply inclusion_injective I g ρ a b ha hb
    exact hvi.trans hui.symm
  refine ⟨v,⟨hvi,?_⟩,?_⟩
  · rw [hv1]
    exact huD
  · intro w hw
    exact HermitianSectionH2.inclusion_injective I g ρ a b ha hb (hw.1.trans hvi.symm)

set_option maxHeartbeats 12000000 in
/-- Exact actual weak graph with a given original-H1 right-hand side, for
every fixed genuine smooth determinant perturbation. -/
theorem mem_positive_perturbed_graph_H1_rhs_iff_H2
    (u : PositiveL2Space C g)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    (u,inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ↔
    ∃ v : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f := by
  constructor
  · intro huf
    have hlift := exists_unique_positive_perturbedH2_lift (C := C) g q hm hq β ρ a b ha hb u f huf
    obtain ⟨v,hv,_⟩ := hlift
    exact ⟨v,hv⟩
  · rintro ⟨v,hu,hf⟩
    have hh := positiveH1Dirac_perturbed_mem_graph C g q hm ρ a b ha hb hq β
      (HermitianSectionH2.toH1 I g ρ a b ha hb v)
    change (HermitianSectionH2.inclusion I g ρ a b ha hb v,_) ∈ _ at hh
    rwa [hu,hf] at hh

set_option maxHeartbeats 16000000 in
/-- Every fixed genuine smooth determinant perturbation has the same actual
minimal H2 regularity for original-H1 right-hand sides. The completed H1
variation is constructed from the genuine moving-frame multiplier. -/
theorem exists_unique_negative_perturbedH2_lift
    (u : NegativeL2Space C g)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (u,inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β)) :
    ∃! v : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f := by
  obtain ⟨u1,hui,huD⟩ := (mem_perturbed_negative_graph_iff_H1 (C := C) g q hm hq β ρ a b ha hb
    u (inclusion I g ρ a b ha hb f)).mp huf
  have hVar := exists_negativeVariationH1_commuting (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨T,hTi⟩ := hVar
  let f0 := f - T u1
  have hf0 : inclusion I g ρ a b ha hb f0 =
      inclusion I g ρ a b ha hb f - negativeVariationL2 g q hm hq β u := by
    exact ((inclusion I g ρ a b ha hb).map_sub f (T u1)).trans
      (congrArg₂ (· - ·) rfl ((hTi u1).trans (congrArg (negativeVariationL2 g q hm hq β) hui)))
  have href := (mem_perturbed_minus_iff_reference g q hm hq β u
    (inclusion I g ρ a b ha hb f)).mp huf
  rw [← hf0] at href
  have hHigher := exists_unique_negative_referenceH2_lift (C := C) g q hm hq ρ a b ha hb u f0 href
  obtain ⟨v,⟨hvi,_⟩,_⟩ := hHigher
  have hv1 : HermitianSectionH2.toH1 I g ρ a b ha hb v = u1 := by
    apply inclusion_injective I g ρ a b ha hb
    exact hvi.trans hui.symm
  refine ⟨v,⟨hvi,?_⟩,?_⟩
  · rw [hv1]
    exact huD
  · intro w hw
    exact HermitianSectionH2.inclusion_injective I g ρ a b ha hb (hw.1.trans hvi.symm)

set_option maxHeartbeats 12000000 in
/-- Exact actual weak graph with a given original-H1 right-hand side, for
every fixed genuine smooth determinant perturbation. -/
theorem mem_negative_perturbed_graph_H1_rhs_iff_H2
    (u : NegativeL2Space C g)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    (u,inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ↔
    ∃ v : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f := by
  constructor
  · intro huf
    have hlift := exists_unique_negative_perturbedH2_lift (C := C) g q hm hq β ρ a b ha hb u f huf
    obtain ⟨v,hv,_⟩ := hlift
    exact ⟨v,hv⟩
  · rintro ⟨v,hu,hf⟩
    have hh := negativeH1Dirac_perturbed_mem_graph C g q hm ρ a b ha hb hq β
      (HermitianSectionH2.toH1 I g ρ a b ha hb v)
    change (HermitianSectionH2.inclusion I g ρ a b ha hb v,_) ∈ _ at hh
    rwa [hu,hf] at hh

end IndexTheory.Index.Spin4.PerturbedH2Domain4

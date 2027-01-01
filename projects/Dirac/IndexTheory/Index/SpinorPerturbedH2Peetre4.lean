import IndexTheory.Index.SpinorPerturbedH2Domain4
import IndexTheory.Index.SpinorReferenceH2Domain4
import IndexTheory.Index.SpinorPerturbedH1Domain4
import IndexTheory.Index.SpinorZeroOrderH1Bound4
import IndexTheory.Index.SpinorPerturbedPeetre4

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.PerturbedH2Peetre4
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
private theorem positive_bound_of_reference
    (K B N : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hbase : ∀ u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      ‖u‖ ≤ B * (‖positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u‖ +
        ‖inclusion I g ρ a b ha hb u‖))
    (href : ∀ (u : PositiveL2Space C g)
      (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
      (u,inclusion I g ρ a b ha hb f) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) →
      ∃! v : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
        positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
          ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f ∧
        ‖v‖ ≤ K * (‖f‖ + ‖u‖))
    (T : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hTi : ∀ u, inclusion I g ρ a b ha hb (T u) =
      positiveVariationL2 g q hm hq β (inclusion I g ρ a b ha hb u)) (hTN : ‖T‖ ≤ N)
    (u : PositiveL2Space C g)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (u,inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β)) :
    ∃! v : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f ∧
      ‖v‖ ≤ (K * (1 + N * B)) * (‖f‖ + ‖u‖) := by
  have hOld := (mem_perturbed_positive_graph_iff_H1 (C := C) g q hm hq β ρ a b ha hb
    u (inclusion I g ρ a b ha hb f)).mp huf
  obtain ⟨u1,hui,huD⟩ := hOld
  have hu1 : ‖u1‖ ≤ B * (‖f‖ + ‖u‖) := by
    have hh := hbase u1
    rw [huD,hui] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (inclusion_norm_le I g ρ a b ha hb f) _) hB)
  let f0 := f - T u1
  have hf0 : inclusion I g ρ a b ha hb f0 =
      inclusion I g ρ a b ha hb f - positiveVariationL2 g q hm hq β u := by
    exact ((inclusion I g ρ a b ha hb).map_sub f (T u1)).trans
      (congrArg₂ (· - ·) rfl ((hTi u1).trans (congrArg (positiveVariationL2 g q hm hq β) hui)))
  have hgraph := (mem_perturbed_plus_iff_reference g q hm hq β u
    (inclusion I g ρ a b ha hb f)).mp huf
  rw [← hf0] at hgraph
  have hHigher := href u f0 hgraph
  obtain ⟨v,⟨hvi,_,hvnorm⟩,_⟩ := hHigher
  have hv1 : HermitianSectionH2.toH1 I g ρ a b ha hb v = u1 :=
    inclusion_injective I g ρ a b ha hb (hvi.trans hui.symm)
  have hTbound : ‖T u1‖ ≤ N * (B * (‖f‖ + ‖u‖)) :=
    (T.le_opNorm u1).trans ((mul_le_mul_of_nonneg_right hTN (norm_nonneg u1)).trans
      (mul_le_mul_of_nonneg_left hu1 hN))
  have hfbound : ‖f0‖ + ‖u‖ ≤ (1 + N * B) * (‖f‖ + ‖u‖) := by
    have hh : ‖f0‖ ≤ ‖f‖ + N * (B * (‖f‖ + ‖u‖)) :=
      (norm_sub_le f (T u1)).trans (add_le_add_right hTbound ‖f‖)
    nlinarith only [hh]
  refine ⟨v,⟨hvi,?_,?_⟩,?_⟩
  · rw [hv1]
    exact huD
  · exact hvnorm.trans ((mul_le_mul_of_nonneg_left hfbound hK).trans_eq (mul_assoc _ _ _).symm)
  · intro w hw
    exact HermitianSectionH2.inclusion_injective I g ρ a b ha hb (hw.1.trans hvi.symm)

set_option maxHeartbeats 16000000 in
private theorem negative_bound_of_reference
    (K B N : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hbase : ∀ u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      ‖u‖ ≤ B * (‖negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u‖ +
        ‖inclusion I g ρ a b ha hb u‖))
    (href : ∀ (u : NegativeL2Space C g)
      (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      (u,inclusion I g ρ a b ha hb f) ∈ minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) →
      ∃! v : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
        negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
          ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f ∧
        ‖v‖ ≤ K * (‖f‖ + ‖u‖))
    (T : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hTi : ∀ u, inclusion I g ρ a b ha hb (T u) =
      negativeVariationL2 g q hm hq β (inclusion I g ρ a b ha hb u)) (hTN : ‖T‖ ≤ N)
    (u : NegativeL2Space C g)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (u,inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β)) :
    ∃! v : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f ∧
      ‖v‖ ≤ (K * (1 + N * B)) * (‖f‖ + ‖u‖) := by
  have hOld := (mem_perturbed_negative_graph_iff_H1 (C := C) g q hm hq β ρ a b ha hb
    u (inclusion I g ρ a b ha hb f)).mp huf
  obtain ⟨u1,hui,huD⟩ := hOld
  have hu1 : ‖u1‖ ≤ B * (‖f‖ + ‖u‖) := by
    have hh := hbase u1
    rw [huD,hui] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (inclusion_norm_le I g ρ a b ha hb f) _) hB)
  let f0 := f - T u1
  have hf0 : inclusion I g ρ a b ha hb f0 =
      inclusion I g ρ a b ha hb f - negativeVariationL2 g q hm hq β u := by
    exact ((inclusion I g ρ a b ha hb).map_sub f (T u1)).trans
      (congrArg₂ (· - ·) rfl ((hTi u1).trans (congrArg (negativeVariationL2 g q hm hq β) hui)))
  have hgraph := (mem_perturbed_minus_iff_reference g q hm hq β u
    (inclusion I g ρ a b ha hb f)).mp huf
  rw [← hf0] at hgraph
  have hHigher := href u f0 hgraph
  obtain ⟨v,⟨hvi,_,hvnorm⟩,_⟩ := hHigher
  have hv1 : HermitianSectionH2.toH1 I g ρ a b ha hb v = u1 :=
    inclusion_injective I g ρ a b ha hb (hvi.trans hui.symm)
  have hTbound : ‖T u1‖ ≤ N * (B * (‖f‖ + ‖u‖)) :=
    (T.le_opNorm u1).trans ((mul_le_mul_of_nonneg_right hTN (norm_nonneg u1)).trans
      (mul_le_mul_of_nonneg_left hu1 hN))
  have hfbound : ‖f0‖ + ‖u‖ ≤ (1 + N * B) * (‖f‖ + ‖u‖) := by
    have hh : ‖f0‖ ≤ ‖f‖ + N * (B * (‖f‖ + ‖u‖)) :=
      (norm_sub_le f (T u1)).trans (add_le_add_right hTbound ‖f‖)
    nlinarith only [hh]
  refine ⟨v,⟨hvi,?_,?_⟩,?_⟩
  · rw [hv1]
    exact huD
  · exact hvnorm.trans ((mul_le_mul_of_nonneg_left hfbound hK).trans_eq (mul_assoc _ _ _).symm)
  · intro w hw
    exact HermitianSectionH2.inclusion_injective I g ρ a b ha hb (hw.1.trans hvi.symm)

set_option maxHeartbeats 16000000 in
/-- One actual H2 bound before BOTH chiral weak solutions, for every fixed
smooth determinant perturbation. The constant is constructed from reference
regularity, the genuine old-H1 lower estimate and the actual H1 variation maps.
There is no smallness assumption or higher-operator premise. -/
theorem exists_perturbed_H2_Peetre_lifts :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (u : PositiveL2Space C g)
        (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
        (u,inclusion I g ρ a b ha hb f) ∈ plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) →
        ∃! v : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
          HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
          positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) =
            inclusion I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖)) ∧
      (∀ (u : NegativeL2Space C g)
        (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
        (u,inclusion I g ρ a b ha hb f) ∈ minusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) →
        ∃! v : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
          HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
          negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) =
            inclusion I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖)) := by
  have hRef := exists_reference_H2_Peetre_lifts (C := C) g q hm hq ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := hRef
  have hBase := PerturbedPeetre4.exists_perturbed_H1_Peetre (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨B,hB,hbp,hbn⟩ := hBase
  have hTp := exists_positiveVariationH1_commuting (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨Tp,hTpi⟩ := hTp
  have hTn := exists_negativeVariationH1_commuting (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨Tn,hTni⟩ := hTn
  let N : ℝ := ‖Tp‖ + ‖Tn‖
  have hN : 0 ≤ N := add_nonneg (norm_nonneg Tp) (norm_nonneg Tn)
  refine ⟨K * (1 + N * B),mul_nonneg hK (by positivity),?_,?_⟩
  · exact positive_bound_of_reference g q hm hq β ρ a b ha hb K B N hK hB hN
      hbp hp Tp hTpi (le_add_of_nonneg_right (norm_nonneg Tn))
  · exact negative_bound_of_reference g q hm hq β ρ a b ha hb K B N hK hB hN
      hbn hn Tn hTni (le_add_of_nonneg_left (norm_nonneg Tp))

end IndexTheory.Index.Spin4.PerturbedH2Peetre4

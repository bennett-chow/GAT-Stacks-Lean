import IndexTheory.Index.SpinorPerturbedH4Domain4
import IndexTheory.Index.SpinorZeroOrderH4Bound4
import IndexTheory.Index.HermitianSectionH5
import IndexTheory.Index.SpinorReferenceH5Domain4
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.PerturbedH5Domain4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH4 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1Dirac4 PerturbedH4Domain4 PerturbedH1Domain4 ZeroOrderH4Four VariationCompact4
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

private theorem property_second_transport {X Y : Type*} (P : X → Y → Prop)
    {x : X} {y z : Y} (h : y = z) (hp : P x y) : P x z := h ▸ hp

private theorem function_value_transport {X Y : Type*} (f : X → Y)
    {x y : X} {z : Y} (h : x = y) (hy : f y = z) : f x = z :=
  (congrArg f h).trans hy

private theorem rhs_norm_bound (x y z N B : ℝ)
    (h : z ≤ x + N * (B * (x + y))) : z + y ≤ (1 + N * B) * (x + y) := by
  nlinarith only [h]

set_option maxHeartbeats 1500000 in
private theorem exists_positiveVariationH4_commuting :
    ∃ T : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      ∀ u, inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T u) =
        positiveVariationL2 g q hm hq β (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) := by
  have hVar := exists_unique_positiveVariationH4 (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,T,hT,_⟩ := hVar
  exact ⟨T,hT.2.2.2.1⟩

set_option maxHeartbeats 1500000 in
private theorem exists_negativeVariationH4_commuting :
    ∃ T : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      ∀ u, inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T u) =
        negativeVariationL2 g q hm hq β (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) := by
  have hVar := exists_unique_negativeVariationH4 (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,T,hT,_⟩ := hVar
  exact ⟨T,hT.2.2.2.1⟩

set_option maxHeartbeats 1500000 in
private theorem positive_bound_of_reference
    (K B N : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hbase : ∀ (u : PositiveL2Space C g)
      (f : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
      (u,HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
        plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
          (perturbedGeometricForms_regularity g q hm hq β) →
      ∃! v : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v = u ∧
        positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
          (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
          (toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v) = HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f ∧
        ‖v‖ ≤ B * (‖f‖ + ‖u‖))
    (href : ∀ (u : PositiveL2Space C g)
      (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
      (u,inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) →
      ∃! v : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v = u ∧
        positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
          ρ a b ha hb (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v) = inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f ∧
        ‖v‖ ≤ K * (‖f‖ + ‖u‖))
    (T : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hTi : ∀ u, inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (T u) =
      positiveVariationL2 g q hm hq β (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) (hTN : ‖T‖ ≤ N)
    (u : PositiveL2Space C g)
    (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (u,inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β)) :
    ∃! v : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v = u ∧
      positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v) = inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f ∧
      ‖v‖ ≤ (K * (1 + N * B)) * (‖f‖ + ‖u‖) := by
  have hOld := hbase u (toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) huf
  obtain ⟨u2,⟨hui,huD,hu2norm⟩,_⟩ := hOld
  have hu2 : ‖u2‖ ≤ B * (‖f‖ + ‖u‖) :=
    hu2norm.trans (mul_le_mul_of_nonneg_left
      (add_le_add (toH3_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) le_rfl) hB)
  let f0 := f - T u2
  have hf0 : inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f0 =
      inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f - positiveVariationL2 g q hm hq β u := by
    exact ((inclusion I g ρ a b ha hb).map_sub f (T u2)).trans
      (congrArg₂ (· - ·) rfl ((hTi u2).trans (congrArg (positiveVariationL2 g q hm hq β) hui)))
  have hgraph := (mem_perturbed_plus_iff_reference g q hm hq β u
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f)).mp huf
  have hHigher := href u f0 (property_second_transport
    (fun x y => (x,y) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) hf0.symm hgraph)
  obtain ⟨v,⟨hvi,_,hvnorm⟩,_⟩ := hHigher
  have hv2 : HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v = u2 :=
    inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (hvi.trans hui.symm)
  have hTop := T.le_opNorm u2
  have hTbound : ‖T u2‖ ≤ N * (B * (‖f‖ + ‖u‖)) :=
    hTop.trans ((mul_le_mul_of_nonneg_right hTN (norm_nonneg u2)).trans
      (mul_le_mul_of_nonneg_left hu2 hN))
  have hfbound : ‖f0‖ + ‖u‖ ≤ (1 + N * B) * (‖f‖ + ‖u‖) := by
    have hh : ‖f0‖ ≤ ‖f‖ + N * (B * (‖f‖ + ‖u‖)) :=
      (norm_sub_le f (T u2)).trans (add_le_add_right hTbound ‖f‖)
    exact rhs_norm_bound _ _ _ N B hh
  refine ⟨v,⟨hvi,?_,?_⟩,?_⟩
  · exact function_value_transport
      (fun z => positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb z)) hv2 huD
  · exact hvnorm.trans ((mul_le_mul_of_nonneg_left hfbound hK).trans_eq (mul_assoc _ _ _).symm)
  · intro w hw
    exact HermitianSectionH5.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (hw.1.trans hvi.symm)

set_option maxHeartbeats 1500000 in
private theorem negative_bound_of_reference
    (K B N : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hbase : ∀ (u : NegativeL2Space C g)
      (f : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      (u,HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
        minusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
          (perturbedGeometricForms_regularity g q hm hq β) →
      ∃! v : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v = u ∧
        negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
          (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
          (toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v) = HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f ∧
        ‖v‖ ≤ B * (‖f‖ + ‖u‖))
    (href : ∀ (u : NegativeL2Space C g)
      (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      (u,inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈ minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) →
      ∃! v : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v = u ∧
        negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
          ρ a b ha hb (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v) = inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f ∧
        ‖v‖ ≤ K * (‖f‖ + ‖u‖))
    (T : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hTi : ∀ u, inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (T u) =
      negativeVariationL2 g q hm hq β (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) (hTN : ‖T‖ ≤ N)
    (u : NegativeL2Space C g)
    (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (u,inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β)) :
    ∃! v : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v = u ∧
      negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v) = inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f ∧
      ‖v‖ ≤ (K * (1 + N * B)) * (‖f‖ + ‖u‖) := by
  have hOld := hbase u (toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) huf
  obtain ⟨u2,⟨hui,huD,hu2norm⟩,_⟩ := hOld
  have hu2 : ‖u2‖ ≤ B * (‖f‖ + ‖u‖) :=
    hu2norm.trans (mul_le_mul_of_nonneg_left
      (add_le_add (toH3_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) le_rfl) hB)
  let f0 := f - T u2
  have hf0 : inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f0 =
      inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f - negativeVariationL2 g q hm hq β u := by
    exact ((inclusion I g ρ a b ha hb).map_sub f (T u2)).trans
      (congrArg₂ (· - ·) rfl ((hTi u2).trans (congrArg (negativeVariationL2 g q hm hq β) hui)))
  have hgraph := (mem_perturbed_minus_iff_reference g q hm hq β u
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f)).mp huf
  have hHigher := href u f0 (property_second_transport
    (fun x y => (x,y) ∈ minusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) hf0.symm hgraph)
  obtain ⟨v,⟨hvi,_,hvnorm⟩,_⟩ := hHigher
  have hv2 : HermitianSectionH5.toH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v = u2 :=
    inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (hvi.trans hui.symm)
  have hTop := T.le_opNorm u2
  have hTbound : ‖T u2‖ ≤ N * (B * (‖f‖ + ‖u‖)) :=
    hTop.trans ((mul_le_mul_of_nonneg_right hTN (norm_nonneg u2)).trans
      (mul_le_mul_of_nonneg_left hu2 hN))
  have hfbound : ‖f0‖ + ‖u‖ ≤ (1 + N * B) * (‖f‖ + ‖u‖) := by
    have hh : ‖f0‖ ≤ ‖f‖ + N * (B * (‖f‖ + ‖u‖)) :=
      (norm_sub_le f (T u2)).trans (add_le_add_right hTbound ‖f‖)
    exact rhs_norm_bound _ _ _ N B hh
  refine ⟨v,⟨hvi,?_,?_⟩,?_⟩
  · exact function_value_transport
      (fun z => negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb z)) hv2 huD
  · exact hvnorm.trans ((mul_le_mul_of_nonneg_left hfbound hK).trans_eq (mul_assoc _ _ _).symm)
  · intro w hw
    exact HermitianSectionH5.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (hw.1.trans hvi.symm)

set_option maxHeartbeats 3000000 in
/-- For every fixed genuine smooth determinant perturbation, ONE uniform
constant controls BOTH original weak chiral equations with literal H4 right-hand
sides in the same faithful minimal H5. The bound is derived from actual perturbed
H4 regularity, actual fixed-smooth H4 variation maps, and reference H5 regularity.
There is no smallness assumption and no H5 multiplier or H5 Dirac premise. -/
theorem exists_perturbed_H5_Peetre_lifts :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (u : PositiveL2Space C g)
        (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
        (u,inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈ plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) →
        ∃! v : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
          HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v = u ∧
          positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v) =
            inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖)) ∧
      (∀ (u : NegativeL2Space C g)
        (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
        (u,inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈ minusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) →
        ∃! v : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
          HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v = u ∧
          negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v) =
            inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖)) := by
  have hRef := ReferenceH5Domain4.exists_reference_H5_Peetre_lifts (C := C) g q hm hq ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := hRef
  have hBase := PerturbedH4Domain4.exists_perturbed_H4_Peetre_lifts (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨B,hB,hbp,hbn⟩ := hBase
  have hTp := exists_positiveVariationH4_commuting (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨Tp,hTpi⟩ := hTp
  have hTn := exists_negativeVariationH4_commuting (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨Tn,hTni⟩ := hTn
  let N : ℝ := ‖Tp‖ + ‖Tn‖
  have hN : 0 ≤ N := add_nonneg (norm_nonneg Tp) (norm_nonneg Tn)
  refine ⟨K * (1 + N * B),mul_nonneg hK (by positivity),?_,?_⟩
  · exact positive_bound_of_reference g q hm hq β ρ a b ha hb K B N hK hB hN
      hbp hp Tp hTpi (le_add_of_nonneg_right (norm_nonneg Tn))
  · exact negative_bound_of_reference g q hm hq β ρ a b ha hb K B N hK hB hN
      hbn hn Tn hTni (le_add_of_nonneg_left (norm_nonneg Tp))

end IndexTheory.Index.Spin4.PerturbedH5Domain4

#lint- only unusedArguments simpNF synTaut

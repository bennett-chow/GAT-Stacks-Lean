import IndexTheory.Index.RoughH4UniformAssembly4
import IndexTheory.Index.SpinorVariationH1JointRealization4
import IndexTheory.Index.SpinorVariationH2JointRealization4
import IndexTheory.Index.SpinorVariationH3JointRealization4

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RoughH4CompletedGain4

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Spin4 Spin4.VariationUniform4 Spin4.VariationCompact4 Spin4.VariationWeitzenbock4
variable {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
open IndexTheory.Index.SpinorVariationH3Bound4
open HermitianSectionH1 Spin4.H1Dirac4 Spin4.BundleDiracComposition4
variable {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd



/-- The actual completed product families discharge all three multiplication
premises, with one constant fixed before the original real-H4 coefficient ball. -/
abbrev exists_uniform_positive_H4_lifts
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
    (R : ℝ) (hR : 0 ≤ R) :=
  let h1 := Spin4.VariationJointCompletion4.exists_positiveH1_family Q ρ a b ha hb q hm hq η c d hc hd
  let V1 := h1.choose_spec.2.choose
  let p1 := h1.choose_spec.2.choose_spec.1
  let h2 := Spin4.VariationJointCompletion4.exists_positiveH2_family Q ρ a b ha hb q hm hq η c d hc hd
  let V2 := h2.choose_spec.2.choose
  let p2 := h2.choose_spec.2.choose_spec.1
  let h3 := Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd
  let V3 := h3.choose_spec.2.choose
  let p3 := h3.choose_spec.2.choose_spec.1
  let h := RoughH4UniformAssembly4.exists_uniform_positive_H4_lifts_of_products
    Q ρ a b ha hb q hm hq η c d hc hd R (h1.choose * R) (h2.choose * R) (h3.choose * R)
    hR (mul_nonneg h1.choose_spec.1 hR) (mul_nonneg h2.choose_spec.1 hR) (mul_nonneg h3.choose_spec.1 hR)
  h.imp (fun _K hK => And.intro hK.1
    (fun (β : realH4Subspace Q ρ a b ha hb) (hβ : ‖β‖ ≤ R) =>
      hK.2 (realToH3 Q ρ a b ha hb β) ((realToH3_norm_le Q ρ a b ha hb β).trans hβ)
        (V1 β) (V2 β) (V3 β) (p1.2.2 β) (p2.2.2 β) (p3.2.2 β)
        ((p1.2.1 β).trans (mul_le_mul_of_nonneg_left hβ h1.choose_spec.1))
        ((p2.2.1 β).trans (mul_le_mul_of_nonneg_left hβ h2.choose_spec.1))
        ((p3.2.1 β).trans (mul_le_mul_of_nonneg_left hβ h3.choose_spec.1))))

/-- The actual completed product families discharge all three multiplication
premises, with one constant fixed before the original real-H4 coefficient ball. -/
abbrev exists_uniform_negative_H4_lifts
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
    (R : ℝ) (hR : 0 ≤ R) :=
  let h1 := Spin4.VariationJointCompletion4.exists_negativeH1_family Q ρ a b ha hb q hm hq η c d hc hd
  let V1 := h1.choose_spec.2.choose
  let p1 := h1.choose_spec.2.choose_spec.1
  let h2 := Spin4.VariationJointCompletion4.exists_negativeH2_family Q ρ a b ha hb q hm hq η c d hc hd
  let V2 := h2.choose_spec.2.choose
  let p2 := h2.choose_spec.2.choose_spec.1
  let h3 := Spin4.VariationJointCompletion4.exists_negativeH3_family Q ρ a b ha hb q hm hq η c d hc hd
  let V3 := h3.choose_spec.2.choose
  let p3 := h3.choose_spec.2.choose_spec.1
  let h := RoughH4UniformAssembly4.exists_uniform_negative_H4_lifts_of_products
    Q ρ a b ha hb q hm hq η c d hc hd R (h1.choose * R) (h2.choose * R) (h3.choose * R)
    hR (mul_nonneg h1.choose_spec.1 hR) (mul_nonneg h2.choose_spec.1 hR) (mul_nonneg h3.choose_spec.1 hR)
  h.imp (fun _K hK => And.intro hK.1
    (fun (β : realH4Subspace Q ρ a b ha hb) (hβ : ‖β‖ ≤ R) =>
      hK.2 (realToH3 Q ρ a b ha hb β) ((realToH3_norm_le Q ρ a b ha hb β).trans hβ)
        (V1 β) (V2 β) (V3 β) (p1.2.2 β) (p2.2.2 β) (p3.2.2 β)
        ((p1.2.1 β).trans (mul_le_mul_of_nonneg_left hβ h1.choose_spec.1))
        ((p2.2.1 β).trans (mul_le_mul_of_nonneg_left hβ h2.choose_spec.1))
        ((p3.2.1 β).trans (mul_le_mul_of_nonneg_left hβ h3.choose_spec.1))))

end IndexTheory.Index.RoughH4CompletedGain4

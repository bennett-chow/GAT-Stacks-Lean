import IndexTheory.Index.RoughH4Assembly4

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RoughH4Inhomogeneous4

private theorem range_of_unique_pair {V X : Type*} (j : V → X) (x : X)
    (A B : V → Prop) (h : ∃! v, A v ∧ B v)
    (hj : ∀ v, A v → j v = x) : ∃ v, j v = x := by
  obtain ⟨v,⟨hv,_⟩,_⟩ := h
  exact ⟨v,hj v hv⟩

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH3Real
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



theorem positive_inhomogeneous_regularity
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
    (β : realH3Subspace Q ρ a b ha hb)
    (M1 : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (M2 : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (M3 : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (hM1 : ∀ v, HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (M1 v) =
      positiveVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    (hM2 : ∀ v, HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (M2 v) =
      positiveVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    (hM3 : ∀ v, HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (M3 v) =
      positiveVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    (u : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (f : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (hD : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) :
    u ∈ (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).range := by
  have hgraph := (RoughH1TransposeGraph4.mem_positiveTransposeGraph_iff_H1
    Q ρ a b ha hb q hm hq η c d hc hd β (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)
      (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f)).mpr ⟨u,rfl,hD⟩
  have hall := RoughH4Assembly4.exists_positive_H4_lifts_of_products
    Q ρ a b ha hb q hm hq η c d hc hd β M1 M2 M3 hM1 hM2 hM3
  have hlift := hall.choose_spec.2 (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) f hgraph
  exact range_of_unique_pair _ u _ _ hlift
    (fun v hvi => HermitianSectionH1.inclusion_injective
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd hvi)

theorem negative_inhomogeneous_regularity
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
    (β : realH3Subspace Q ρ a b ha hb)
    (M1 : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (M2 : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (M3 : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (hM1 : ∀ v, HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (M1 v) =
      negativeVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v))
    (hM2 : ∀ v, HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (M2 v) =
      negativeVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v))
    (hM3 : ∀ v, HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (M3 v) =
      negativeVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v))
    (u : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (f : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (hD : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) :
    u ∈ (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).range := by
  have hgraph := (RoughH1TransposeGraph4.mem_negativeTransposeGraph_iff_H1
    Q ρ a b ha hb q hm hq η c d hc hd β (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u)
      (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f)).mpr ⟨u,rfl,hD⟩
  have hall := RoughH4Assembly4.exists_negative_H4_lifts_of_products
    Q ρ a b ha hb q hm hq η c d hc hd β M1 M2 M3 hM1 hM2 hM3
  have hlift := hall.choose_spec.2 (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) f hgraph
  exact range_of_unique_pair _ u _ _ hlift
    (fun v hvi => HermitianSectionH1.inclusion_injective
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd hvi)


end IndexTheory.Index.RoughH4Inhomogeneous4

import IndexTheory.Index.RoughH1DiracFamily4
import IndexTheory.Index.SpinorH4Realization4

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RoughH4ProductRealization4

private def sum_comp {X Y Z : Type*}
    [AddCommMonoid X] [Module ℂ X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module ℂ Y] [TopologicalSpace Y]
    [AddCommMonoid Z] [Module ℂ Z] [TopologicalSpace Z] [ContinuousAdd Z]
    (D : X →L[ℂ] Z) (T : Y →L[ℂ] Z) (J : X →L[ℂ] Y) := D + T.comp J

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
/-- Actual bounded H4-to-H3 map constructed from reference Dirac and a supplied
H3 multiplication realization. No higher operator is assumed. -/
def positiveH4Dirac
    (M3 : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  sum_comp (Spin4.H4Realization4.positiveH4Dirac C (geometricForms g q hm hq) g q hm hq (geometricForms_regularity g q hm hq) η c d hc hd) M3 (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)

/-- The exact original-H1/L2 commuting square. Only the H3 product diagram is needed. -/
theorem positiveH4Dirac_inclusion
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
    (M3 : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (hM3 : ∀ v, HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (M3 v) =
      positiveVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :
    HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (positiveH4Dirac (C := C) q hm hq η c d hc hd M3 u) =
      RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) := by
  change HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd
      ((Spin4.H4Realization4.positiveH4Dirac C (geometricForms g q hm hq) g q hm hq (geometricForms_regularity g q hm hq) η c d hc hd) u + M3 (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)) =
    (Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd) (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) +
      positiveVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u))
  exact (map_add (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) _ _).trans
    (congrArg₂ (· + ·)
      (Spin4.H4Realization4.positiveH4Dirac_inclusion C (geometricForms g q hm hq) g q hm hq
        (geometricForms_regularity g q hm hq) η c d hc hd u)
      (hM3 (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)))

/-- Actual bounded H4-to-H3 map constructed from reference Dirac and a supplied
H3 multiplication realization. No higher operator is assumed. -/
def negativeH4Dirac
    (M3 : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  sum_comp (Spin4.H4Realization4.negativeH4Dirac C (geometricForms g q hm hq) g q hm hq (geometricForms_regularity g q hm hq) η c d hc hd) M3 (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)

/-- The exact original-H1/L2 commuting square. Only the H3 product diagram is needed. -/
theorem negativeH4Dirac_inclusion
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
    (M3 : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (hM3 : ∀ v, HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (M3 v) =
      negativeVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v))
    (u : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :
    HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (negativeH4Dirac (C := C) q hm hq η c d hc hd M3 u) =
      RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) := by
  change HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
      ((Spin4.H4Realization4.negativeH4Dirac C (geometricForms g q hm hq) g q hm hq (geometricForms_regularity g q hm hq) η c d hc hd) u + M3 (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u)) =
    (Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) η c d hc hd) (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) +
      negativeVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u))
  exact (map_add (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) _ _).trans
    (congrArg₂ (· + ·)
      (Spin4.H4Realization4.negativeH4Dirac_inclusion C (geometricForms g q hm hq) g q hm hq
        (geometricForms_regularity g q hm hq) η c d hc hd u)
      (hM3 (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u)))


end IndexTheory.Index.RoughH4ProductRealization4

import IndexTheory.Index.CovectorH4LocalC1
import IndexTheory.Index.SpinorMixedFrameSmoothness4
import IndexTheory.Index.SpinorChartCoefficientExtension4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.RoughPotentialC1_4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionChartL2
open MetricComplexCotangent MetricCotangentH4Real
open MixedFrameCutoffVariation4 MixedFrameSmoothness4
open ChartCoefficientExtension4 ChartCoefficients4 BundleDiracComposition4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))

private theorem coefficient_contDiffOn
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {ι κ : Type*} {C : SpinCCocycle4 I M ι}
    (g : SmoothRiemannianMetric I M) (Q : MetricCoframeCover g κ)
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c r d : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hc : tsupport η ⊆ (chartAt H c).source)
    (hd : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (β : realH4Subspace Q ρ a b ha hb)
    (α : EuStd → C4) (hα : Continuous α)
    (hAE : α =ᵐ[volume]
      (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hc hd
        (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb β.1) : EuStd → C4)) :
    ContDiffOn ℝ 1 α (mixedFrameDomain (C := C) g Q c r d) := by
  intro y hy
  have hy' := (mem_mixedFrameDomain (C := C) g Q c r d y).mp hy
  have hx : chartInverse (I := I) c y ∈ (chartAt H c).source := by
    simpa only [chartInverse, extChartAt_source] using (extChartAt I c).map_target hy'.1
  have heq : toEuclidean (extChartAt I c (chartInverse (I := I) c y)) = y :=
    (congrArg toEuclidean ((extChartAt I c).right_inv hy'.1)).trans
      (toEuclidean.apply_symm_apply y)
  have hreg := CovectorH4LocalC1.continuous_representative_contDiffAt
    Q ρ a b ha hb c d (chartInverse (I := I) c y) hη hc hd hx hy'.2.2 β.1 α hα hAE
  exact (heq ▸ hreg).contDiffWithinAt

/-- The actual normalized mixed-frame variation potential of the SAME original
real-H4 coefficient representative is C1; no coefficient regularity is assumed. -/
theorem positive_potential_contDiffOn
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {ι κ : Type*} {C : SpinCCocycle4 I M ι}
    (g : SmoothRiemannianMetric I M) (Q : MetricCoframeCover g κ)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c r d : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hc : tsupport η ⊆ (chartAt H c).source)
    (hd : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (β : realH4Subspace Q ρ a b ha hb)
    (α : EuStd → C4) (hα : Continuous α)
    (hAE : α =ᵐ[volume]
      (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hc hd
        (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb β.1) : EuStd → C4)) :
    ContDiffOn ℝ 1 (fun y => positiveMixedField (C := C) g Q q c r d y (α y))
      (mixedFrameDomain (C := C) g Q c r d) := by
  exact ((contDiffOn_positiveMixedField g Q q hq c r d).of_le (by simp)).clm_apply
    (coefficient_contDiffOn g Q ρ a b ha hb c r d hη hc hd β α hα hAE)

/-- The actual normalized mixed-frame variation potential of the SAME original
real-H4 coefficient representative is C1; no coefficient regularity is assumed. -/
theorem negative_potential_contDiffOn
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {ι κ : Type*} {C : SpinCCocycle4 I M ι}
    (g : SmoothRiemannianMetric I M) (Q : MetricCoframeCover g κ)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c r d : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hc : tsupport η ⊆ (chartAt H c).source)
    (hd : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (β : realH4Subspace Q ρ a b ha hb)
    (α : EuStd → C4) (hα : Continuous α)
    (hAE : α =ᵐ[volume]
      (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hc hd
        (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb β.1) : EuStd → C4)) :
    ContDiffOn ℝ 1 (fun y => negativeMixedField (C := C) g Q q c r d y (α y))
      (mixedFrameDomain (C := C) g Q c r d) := by
  exact ((contDiffOn_negativeMixedField g Q q hq c r d).of_le (by simp)).clm_apply
    (coefficient_contDiffOn g Q ρ a b ha hb c r d hη hc hd β α hα hAE)

/-- The full actual extended reference zeroth coefficient plus normalized
rough variation is C1 on the genuine independent-frame overlap. -/
theorem positive_zeroth_contDiffOn
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {ι κ : Type*} {C : SpinCCocycle4 I M ι}
    (g : SmoothRiemannianMetric I M) (Q : MetricCoframeCover g κ)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c r d : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hc : tsupport η ⊆ (chartAt H c).source)
    (hd : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (β : realH4Subspace Q ρ a b ha hb)
    (α : EuStd → C4) (hα : Continuous α)
    (hAE : α =ᵐ[volume]
      (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hc hd
        (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb β.1) : EuStd → C4))
    (hm : MatchesMetricCoframes (C := C) g q)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) c r) :
    ContDiffOn ℝ 1 (fun y =>
      extendedPositiveCoefficient (geometricForms (C := C) g q hm hq) g q c r hK hKΩ none y +
      positiveMixedField (C := C) g Q q c r d y (α y))
      (mixedFrameDomain (C := C) g Q c r d) := by
  have href := (extendedPositiveCoefficient_properties
    (geometricForms (C := C) g q hm hq) g q
    (geometricForms_regularity (C := C) g q hm hq) c r hK hKΩ none).1
  exact (href.of_le (by simp)).contDiffOn.add
    (positive_potential_contDiffOn g Q q hq ρ a b ha hb c r d hη hc hd β α hα hAE)

/-- The full actual extended reference zeroth coefficient plus normalized
rough variation is C1 on the genuine independent-frame overlap. -/
theorem negative_zeroth_contDiffOn
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {ι κ : Type*} {C : SpinCCocycle4 I M ι}
    (g : SmoothRiemannianMetric I M) (Q : MetricCoframeCover g κ)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c r d : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hc : tsupport η ⊆ (chartAt H c).source)
    (hd : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (β : realH4Subspace Q ρ a b ha hb)
    (α : EuStd → C4) (hα : Continuous α)
    (hAE : α =ᵐ[volume]
      (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hc hd
        (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb β.1) : EuStd → C4))
    (hm : MatchesMetricCoframes (C := C) g q)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) c r) :
    ContDiffOn ℝ 1 (fun y =>
      extendedNegativeCoefficient (geometricForms (C := C) g q hm hq) g q c r hK hKΩ none y +
      negativeMixedField (C := C) g Q q c r d y (α y))
      (mixedFrameDomain (C := C) g Q c r d) := by
  have href := (extendedNegativeCoefficient_properties
    (geometricForms (C := C) g q hm hq) g q
    (geometricForms_regularity (C := C) g q hm hq) c r hK hKΩ none).1
  exact (href.of_le (by simp)).contDiffOn.add
    (negative_potential_contDiffOn g Q q hq ρ a b ha hb c r d hη hc hd β α hα hAE)

end IndexTheory.Index.Spin4.RoughPotentialC1_4

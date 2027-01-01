import IndexTheory.Index.SpinorRoughVariationChartAE4
import IndexTheory.Index.MetricCotangentH4Real
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.RoughVariationH4ChartAE4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionChartL2
open MetricComplexCotangent MetricCotangentH3Real MetricCotangentH4Real SpinorVariationH3Bound4
open VariationCompact4 VariationWeitzenbock4 MixedFrameCutoffVariation4
open BundleCliffordCompatibility4 RoughVariationChartAE4
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {κ ι : Type*} {C : SpinCCocycle4 I M κ}
  {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (c b d : M) {χ η : M → ℝ}
  (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (hχc : tsupport χ ⊆ (chartAt H c).source)
  (hχC : tsupport χ ⊆ C.baseSet (C.indexAt b))
  (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt d))
  (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
  (hηc : tsupport η ⊆ (chartAt H c).source)
  (hηQ : tsupport η ⊆ Q.baseSet (Q.indexAt d))
  (hηone : ∀ x ∈ tsupport χ, η x = 1)


/-- The actual half-Clifford identity on original real H4 uses its original L2
coefficient representative. It is the lower H3 family through the faithful projection. -/
theorem positiveVariationH4_chart_ae
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {κ ι : Type*} {C : SpinCCocycle4 I M κ}
  {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
(c b d : M) {χ η : M → ℝ}
  (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (hχc : tsupport χ ⊆ (chartAt H c).source)
  (hχC : tsupport χ ⊆ C.baseSet (C.indexAt b))
  (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt d))
  (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
  (hηc : tsupport η ⊆ (chartAt H c).source)
  (hηQ : tsupport η ⊆ Q.baseSet (Q.indexAt d))
  (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (β : realH4Subspace Q ρ a₀ b₀ ha₀ hb₀) (u : PositiveL2Space C g) :
    (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c b hχ hχc hχC
      (positiveVariationH3 Q ρ a₀ b₀ ha₀ hb₀ q hm hq
        (realToH3 Q ρ a₀ b₀ ha₀ hb₀ β) u) : EuStd → negativeSpinors) =ᵐ[volume]
    fun y => (Complex.I / 2 : ℂ) • chiralSymbolPlus
      (chartMixedCovector (C := C) g Q q c b d y
        (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hηc hηQ
          (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber)
            I g ρ a₀ b₀ ha₀ hb₀ β.1) y))
      (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c b hχ hχc hχC u y) := by
  exact positiveVariationH3_chart_ae Q ρ a₀ b₀ ha₀ hb₀ q hm hq c b d
    hχ hχc hχC hχQ hη hηc hηQ hηone (realToH3 Q ρ a₀ b₀ ha₀ hb₀ β) u

/-- The actual half-Clifford identity on original real H4 uses its original L2
coefficient representative. It is the lower H3 family through the faithful projection. -/
theorem negativeVariationH4_chart_ae
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {κ ι : Type*} {C : SpinCCocycle4 I M κ}
  {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
(c b d : M) {χ η : M → ℝ}
  (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (hχc : tsupport χ ⊆ (chartAt H c).source)
  (hχC : tsupport χ ⊆ C.baseSet (C.indexAt b))
  (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt d))
  (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
  (hηc : tsupport η ⊆ (chartAt H c).source)
  (hηQ : tsupport η ⊆ Q.baseSet (Q.indexAt d))
  (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (β : realH4Subspace Q ρ a₀ b₀ ha₀ hb₀) (u : NegativeL2Space C g) :
    (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c b hχ hχc hχC
      (negativeVariationH3 Q ρ a₀ b₀ ha₀ hb₀ q hm hq
        (realToH3 Q ρ a₀ b₀ ha₀ hb₀ β) u) : EuStd → positiveSpinors) =ᵐ[volume]
    fun y => (Complex.I / 2 : ℂ) • chiralSymbolMinus
      (chartMixedCovector (C := C) g Q q c b d y
        (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hηc hηQ
          (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber)
            I g ρ a₀ b₀ ha₀ hb₀ β.1) y))
      (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c b hχ hχc hχC u y) := by
  exact negativeVariationH3_chart_ae Q ρ a₀ b₀ ha₀ hb₀ q hm hq c b d
    hχ hχc hχC hχQ hη hηc hηQ hηone (realToH3 Q ρ a₀ b₀ ha₀ hb₀ β) u

end IndexTheory.Index.Spin4.RoughVariationH4ChartAE4

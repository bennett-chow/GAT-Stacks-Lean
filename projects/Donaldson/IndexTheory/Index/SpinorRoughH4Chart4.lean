import IndexTheory.Index.RoughH4PositiveFacade4
import IndexTheory.Index.RoughH4NegativeFacade4
import IndexTheory.Index.SpinorRoughH1Chart4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.RoughH4Chart4
private theorem chart_eq_ae {X α F : Type*}
    [MeasurableSpace α] [NormedAddCommGroup F] {μ : MeasureTheory.Measure α}
    (T : X → MeasureTheory.Lp F 2 μ) (x y : X) (f : α → F)
    (hxy : x = y) (hy : (T y : α → F) =ᵐ[μ] f) :
    (T x : α → F) =ᵐ[μ] f :=
  hxy.symm ▸ hy

open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
open WeakDirac4 WeakLocalization4 H1Dirac4 H1ChartDerivatives4
open ChartCoefficientExtension4 ChartCoefficients4 CompletedH1Chart4
open BundleDiracComposition4 MetricComplexCotangent MetricCotangentH4Real
open SpinorVariationH3Bound4 MixedFrameCutoffVariation4
open scoped Manifold ContDiff Topology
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
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


variable {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (θ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (θ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (θ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
/-- Full first-order chart identity for the actual named H4 operator, using
the same original H1 projection and jets. Frames and cutoffs remain independent. -/
theorem positive_cutoff_output_ae
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (θ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (θ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (θ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (c d e : M) (χ η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hηd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    (hχQ : tsupport (χ : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    (hηQ : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) c d)
    (hχK : (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) ⊆ K)
    (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    let u1 := HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u
    (chartL2 I g c d χ.contMDiff hc hd
      (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (RoughH4CompletedOperator4.positiveH4Dirac Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u)) : EuStd → negativeSpinors) =ᵐ[volume]
    fun y => (∑ j, extendedPositiveCoefficient (geometricForms g q hm hq) g q c d hK hKΩ (some j) y
      (positiveDerivative (geometricForms g q hm hq) g q (geometricForms_regularity g q hm hq) ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) u1 y)) +
      extendedPositiveCoefficient (geometricForms g q hm hq) g q c d hK hKΩ none y
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u1) y) -
      chartL2 I g c d η.contMDiff hηc hηd
        (positiveCutoffSymbolL2 g q hm hq χ.contMDiff (inclusion I g ρ a b ha hb u1)) y +
      (Complex.I / 2 : ℂ) • chiralSymbolPlus
        (chartMixedCovector (C := C) g Q q c d e y
          (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c e η.contMDiff hηc hηQ
            (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber)
              I g θ a₀ b₀ ha₀ hb₀ β.1) y))
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u1) y) := by
  exact chart_eq_ae
    (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd) _ _ _
    (RoughH4CompletedOperator4.positiveH4Dirac_inclusion Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u)
    (RoughH1Chart4.positive_cutoff_output_ae g q hm hq ρ a b ha hb
      Q θ a₀ b₀ ha₀ hb₀ c d e χ η hc hd hηc hηd hχQ hηQ hK hKΩ hχK he β
      (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u))


/-- Full first-order chart identity for the actual named H4 operator, using
the same original H1 projection and jets. Frames and cutoffs remain independent. -/
theorem negative_cutoff_output_ae
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (θ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (θ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (θ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (c d e : M) (χ η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hηd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    (hχQ : tsupport (χ : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    (hηQ : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) c d)
    (hχK : (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) ⊆ K)
    (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    let u1 := HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u
    (chartL2 I g c d χ.contMDiff hc hd
      (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (RoughH4CompletedOperator4.negativeH4Dirac Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u)) : EuStd → positiveSpinors) =ᵐ[volume]
    fun y => (∑ j, extendedNegativeCoefficient (geometricForms g q hm hq) g q c d hK hKΩ (some j) y
      (negativeDerivative (geometricForms g q hm hq) g q (geometricForms_regularity g q hm hq) ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) u1 y)) +
      extendedNegativeCoefficient (geometricForms g q hm hq) g q c d hK hKΩ none y
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u1) y) -
      chartL2 I g c d η.contMDiff hηc hηd
        (negativeCutoffSymbolL2 g q hm hq χ.contMDiff (inclusion I g ρ a b ha hb u1)) y +
      (Complex.I / 2 : ℂ) • chiralSymbolMinus
        (chartMixedCovector (C := C) g Q q c d e y
          (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c e η.contMDiff hηc hηQ
            (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber)
              I g θ a₀ b₀ ha₀ hb₀ β.1) y))
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u1) y) := by
  exact chart_eq_ae
    (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd) _ _ _
    (RoughH4CompletedOperator4.negativeH4Dirac_inclusion Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u)
    (RoughH1Chart4.negative_cutoff_output_ae g q hm hq ρ a b ha hb
      Q θ a₀ b₀ ha₀ hb₀ c d e χ η hc hd hηc hηd hχQ hηQ hK hKΩ hχK he β
      (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u))

end IndexTheory.Index.Spin4.RoughH4Chart4

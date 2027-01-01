import IndexTheory.Index.SpinorCompletedH1Chart4
import IndexTheory.Index.SpinorRoughVariationH4ChartAE4
import IndexTheory.Index.RoughH1DiracFamily4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.RoughH1Chart4
private theorem chart_sum_comp {X Y Z W : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [ContinuousAdd Z]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (T : Z →L[ℂ] W) (D : X →L[ℂ] Z) (V : Y →L[ℂ] Z)
    (J : X →L[ℂ] Y) (u : X) :
    T ((D + V.comp J) u) = T (D u) + T (V (J u)) :=
  map_add T _ _

private theorem lp_add_ae {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : MeasureTheory.Measure α} (a b z : MeasureTheory.Lp F 2 μ) (f g : α → F)
    (hz : z = a + b) (ha : (a : α → F) =ᵐ[μ] f) (hb : (b : α → F) =ᵐ[μ] g) :
    (z : α → F) =ᵐ[μ] fun x => f x + g x := by
  subst z
  filter_upwards [MeasureTheory.Lp.coeFn_add a b, ha, hb] with x hx hax hbx
  exact hx.trans (congrArg₂ (· + ·) hax hbx)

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
/-- The actual rough H1 Dirac operator has the full finite first-order
chart expression for every original realH4 coefficient and original H1 spinor.
The spin and coefficient frames remain independent. -/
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
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    (chartL2 I g c d χ.contMDiff hc hd
      (RoughH1DiracFamily4.positiveH1Dirac Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb
        (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u) : EuStd → negativeSpinors) =ᵐ[volume]
    fun y => (∑ j, extendedPositiveCoefficient (geometricForms g q hm hq) g q c d hK hKΩ (some j) y
      (positiveDerivative (geometricForms g q hm hq) g q (geometricForms_regularity g q hm hq) ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) u y)) +
      extendedPositiveCoefficient (geometricForms g q hm hq) g q c d hK hKΩ none y
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) y) -
      chartL2 I g c d η.contMDiff hηc hηd
        (positiveCutoffSymbolL2 g q hm hq χ.contMDiff (inclusion I g ρ a b ha hb u)) y +
      (Complex.I / 2 : ℂ) • chiralSymbolPlus
        (chartMixedCovector (C := C) g Q q c d e y
          (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c e η.contMDiff hηc hηQ
            (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber)
              I g θ a₀ b₀ ha₀ hb₀ β.1) y))
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) y) := by
  have href := CompletedH1Chart4.positive_cutoff_output_ae g q hm hq
    (geometricForms g q hm hq) (geometricForms_regularity g q hm hq) ρ a b ha hb
    c d χ η hc hd hηc hηd hK hKΩ hχK he u
  have hvar := RoughVariationH4ChartAE4.positiveVariationH4_chart_ae
    Q θ a₀ b₀ ha₀ hb₀ q hm hq c d e χ.contMDiff hc hd hχQ
    η.contMDiff hηc hηQ he β (inclusion I g ρ a b ha hb u)
  let Y₀ := chartL2 I g c d χ.contMDiff hc hd
    (H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb u)
  let V₀ := chartL2 I g c d χ.contMDiff hc hd
    (positiveVariationH3 Q θ a₀ b₀ ha₀ hb₀ q hm hq (realToH3 Q θ a₀ b₀ ha₀ hb₀ β)
      (inclusion I g ρ a b ha hb u))
  have hadd : chartL2 I g c d χ.contMDiff hc hd
      (RoughH1DiracFamily4.positiveH1Dirac Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb
        (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u) = Y₀ + V₀ := by
    exact chart_sum_comp (chartL2 I g c d χ.contMDiff hc hd)
      (H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb)
      (positiveVariationH3 Q θ a₀ b₀ ha₀ hb₀ q hm hq (realToH3 Q θ a₀ b₀ ha₀ hb₀ β))
      (inclusion I g ρ a b ha hb) u
  exact lp_add_ae Y₀ V₀ _ _ _ hadd href hvar
/-- The actual rough H1 Dirac operator has the full finite first-order
chart expression for every original realH4 coefficient and original H1 spinor.
The spin and coefficient frames remain independent. -/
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
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    (chartL2 I g c d χ.contMDiff hc hd
      (RoughH1DiracFamily4.negativeH1Dirac Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb
        (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u) : EuStd → positiveSpinors) =ᵐ[volume]
    fun y => (∑ j, extendedNegativeCoefficient (geometricForms g q hm hq) g q c d hK hKΩ (some j) y
      (negativeDerivative (geometricForms g q hm hq) g q (geometricForms_regularity g q hm hq) ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) u y)) +
      extendedNegativeCoefficient (geometricForms g q hm hq) g q c d hK hKΩ none y
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) y) -
      chartL2 I g c d η.contMDiff hηc hηd
        (negativeCutoffSymbolL2 g q hm hq χ.contMDiff (inclusion I g ρ a b ha hb u)) y +
      (Complex.I / 2 : ℂ) • chiralSymbolMinus
        (chartMixedCovector (C := C) g Q q c d e y
          (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c e η.contMDiff hηc hηQ
            (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber)
              I g θ a₀ b₀ ha₀ hb₀ β.1) y))
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) y) := by
  have href := CompletedH1Chart4.negative_cutoff_output_ae g q hm hq
    (geometricForms g q hm hq) (geometricForms_regularity g q hm hq) ρ a b ha hb
    c d χ η hc hd hηc hηd hK hKΩ hχK he u
  have hvar := RoughVariationH4ChartAE4.negativeVariationH4_chart_ae
    Q θ a₀ b₀ ha₀ hb₀ q hm hq c d e χ.contMDiff hc hd hχQ
    η.contMDiff hηc hηQ he β (inclusion I g ρ a b ha hb u)
  let Y₀ := chartL2 I g c d χ.contMDiff hc hd
    (H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb u)
  let V₀ := chartL2 I g c d χ.contMDiff hc hd
    (negativeVariationH3 Q θ a₀ b₀ ha₀ hb₀ q hm hq (realToH3 Q θ a₀ b₀ ha₀ hb₀ β)
      (inclusion I g ρ a b ha hb u))
  have hadd : chartL2 I g c d χ.contMDiff hc hd
      (RoughH1DiracFamily4.negativeH1Dirac Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb
        (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u) = Y₀ + V₀ := by
    exact chart_sum_comp (chartL2 I g c d χ.contMDiff hc hd)
      (H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb)
      (negativeVariationH3 Q θ a₀ b₀ ha₀ hb₀ q hm hq (realToH3 Q θ a₀ b₀ ha₀ hb₀ β))
      (inclusion I g ρ a b ha hb) u
  exact lp_add_ae Y₀ V₀ _ _ _ hadd href hvar

end IndexTheory.Index.Spin4.RoughH1Chart4
#lint- only unusedArguments simpNF synTaut

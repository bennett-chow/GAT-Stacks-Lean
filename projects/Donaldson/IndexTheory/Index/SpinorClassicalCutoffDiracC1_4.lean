import IndexTheory.Index.SpinorClassicalCutoffDirac4
import IndexTheory.Index.CovectorH4LocalC1
import IndexTheory.Index.CovectorH4ChartReality4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 700000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.ClassicalCutoffDiracC1_4
open Filter Set MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction

private theorem enrich_cutoff {F A S O : Type*}
    {P : F → Prop} {Q : A → Prop} {R : S → Prop} {T : O → Prop}
    {U : F → Prop} {V : A → Prop} {W : S → Prop} {X : O → Prop}
    {Y : F → A → S → O → Prop} {Z : A → Prop}
    (h : ∃ f a s o, P f ∧ Q a ∧ R s ∧ T o ∧ U f ∧ V a ∧ W s ∧ X o ∧ Y f a s o)
    (k : ∀ a, Q a → V a → Z a) :
    ∃ f a s o, P f ∧ Q a ∧ R s ∧ T o ∧ U f ∧ V a ∧ W s ∧ X o ∧ Y f a s o ∧ Z a := by
  obtain ⟨f,a,s,o,hp,hq,hr,ht,hu,hv,hw,hx,hy⟩ := h
  exact ⟨f,a,s,o,hp,hq,hr,ht,hu,hv,hw,hx,hy,k a hq hv⟩

open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
open WeakDirac4 WeakLocalization4 H1Dirac4 H1ChartDerivatives4
open ChartCoefficientExtension4 ChartCoefficients4 CompletedH1Chart4
open BundleDiracComposition4 MetricComplexCotangent MetricCotangentH4Real
open SpinorVariationH3Bound4 MixedFrameCutoffVariation4 MixedFrameSmoothness4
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
private local instance positiveH5Group : NormedAddCommGroup
    (HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedAddCommGroup (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance positiveH5Space : NormedSpace ℂ
    (HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance negativeH5Group : NormedAddCommGroup
    (HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedAddCommGroup (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
private local instance negativeH5Space : NormedSpace ℂ
    (HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
/-- Same actual cutoff equation and all original witnesses, with the coefficient
witness locally C1 on its genuine chart overlap and pointwise real everywhere. -/
theorem exists_positive_pointwise_cutoff_equation_C1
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
    (j : J) (e : M) (ξ η : C^∞⟮I, M; ℝ⟯)
    (hξa : tsupport (ξ : M → ℝ) ⊆ (chartAt H (a j)).source)
    (hηa : tsupport (η : M → ℝ) ⊆ (chartAt H (a j)).source)
    (hηb : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt (b j)))
    (hχQ : tsupport ((ξ * ρ j) : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    (hηQ : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) (a j) (b j))
    (hχK : (fun x => toEuclidean (extChartAt I (a j) x)) '' tsupport ((ξ * ρ j) : M → ℝ) ⊆ K)
    (he : ∀ x ∈ tsupport ((ξ * ρ j) : M → ℝ), η x = 1)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    ∃ (f : EuStd → positiveSpinors) (α : EuStd → C4) (s o : EuStd → negativeSpinors),
      ContDiff ℝ 2 f ∧ Continuous α ∧ Continuous s ∧ Continuous o ∧
      f =ᵐ[volume] (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) : EuStd → positiveSpinors) ∧ α =ᵐ[volume] (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g (a j) e η.contMDiff hηa hηQ (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g θ a₀ b₀ ha₀ hb₀ β.1) : EuStd → C4) ∧
      s =ᵐ[volume] (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g (a j) (b j) η.contMDiff hηa hηb (positiveCutoffSymbolL2 g q hm hq (ξ * ρ j).contMDiff (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) : EuStd → negativeSpinors) ∧ o =ᵐ[volume] (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (RoughH4CompletedOperator4.positiveH4Dirac (C := C) Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β (HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u))) : EuStd → negativeSpinors) ∧
      let r : EuStd → negativeSpinors := (fun y => (∑ i, extendedPositiveCoefficient (geometricForms (C := C) g q hm hq) g q (a j) (b j) hK hKΩ (some i) y (fderiv ℝ f y (EuclideanSpace.single i 1))) + extendedPositiveCoefficient (geometricForms (C := C) g q hm hq) g q (a j) (b j) hK hKΩ none y (f y) - s y + (Complex.I / 2 : ℂ) • chiralSymbolPlus (chartMixedCovector (C := C) g Q q (a j) (b j) e y (α y)) (f y))
      (r =ᵐ[volume] o ∧ Set.EqOn r o (mixedFrameDomain (C := C) g Q (a j) (b j) e)) ∧
      (∀ x ∈ (chartAt H (a j)).source, x ∈ Q.baseSet (Q.indexAt e) →
        ContDiffAt ℝ 1 α (toEuclidean (extChartAt I (a j) x))) ∧
      (∀ y, MetricCotangentH1Real.modelConjugation (α y) = α y) := by
  have hactual := ClassicalCutoffDirac4.exists_positive_pointwise_cutoff_equation
    g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
    j e ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he β u
  refine enrich_cutoff hactual ?_
  intro α hα hAE
  constructor
  · intro x hxc hxd
    exact CovectorH4LocalC1.continuous_representative_contDiffAt
      Q θ a₀ b₀ ha₀ hb₀ (a j) e x η.contMDiff hηa hηQ hxc hxd β.1 α hα hAE
  · exact CovectorH4ChartReality4.continuous_representative_real
      Q θ a₀ b₀ ha₀ hb₀ (a j) e η.contMDiff hηa hηQ β α hα hAE

/-- Same actual cutoff equation and all original witnesses, with the coefficient
witness locally C1 on its genuine chart overlap and pointwise real everywhere. -/
theorem exists_negative_pointwise_cutoff_equation_C1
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
    (j : J) (e : M) (ξ η : C^∞⟮I, M; ℝ⟯)
    (hξa : tsupport (ξ : M → ℝ) ⊆ (chartAt H (a j)).source)
    (hηa : tsupport (η : M → ℝ) ⊆ (chartAt H (a j)).source)
    (hηb : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt (b j)))
    (hχQ : tsupport ((ξ * ρ j) : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    (hηQ : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) (a j) (b j))
    (hχK : (fun x => toEuclidean (extChartAt I (a j) x)) '' tsupport ((ξ * ρ j) : M → ℝ) ⊆ K)
    (he : ∀ x ∈ tsupport ((ξ * ρ j) : M → ℝ), η x = 1)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    ∃ (f : EuStd → negativeSpinors) (α : EuStd → C4) (s o : EuStd → positiveSpinors),
      ContDiff ℝ 2 f ∧ Continuous α ∧ Continuous s ∧ Continuous o ∧
      f =ᵐ[volume] (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) : EuStd → negativeSpinors) ∧ α =ᵐ[volume] (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g (a j) e η.contMDiff hηa hηQ (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g θ a₀ b₀ ha₀ hb₀ β.1) : EuStd → C4) ∧
      s =ᵐ[volume] (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g (a j) (b j) η.contMDiff hηa hηb (negativeCutoffSymbolL2 g q hm hq (ξ * ρ j).contMDiff (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) : EuStd → positiveSpinors) ∧ o =ᵐ[volume] (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (RoughH4CompletedOperator4.negativeH4Dirac (C := C) Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β (HermitianSectionH5.toH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u))) : EuStd → positiveSpinors) ∧
      let r : EuStd → positiveSpinors := (fun y => (∑ i, extendedNegativeCoefficient (geometricForms (C := C) g q hm hq) g q (a j) (b j) hK hKΩ (some i) y (fderiv ℝ f y (EuclideanSpace.single i 1))) + extendedNegativeCoefficient (geometricForms (C := C) g q hm hq) g q (a j) (b j) hK hKΩ none y (f y) - s y + (Complex.I / 2 : ℂ) • chiralSymbolMinus (chartMixedCovector (C := C) g Q q (a j) (b j) e y (α y)) (f y))
      (r =ᵐ[volume] o ∧ Set.EqOn r o (mixedFrameDomain (C := C) g Q (a j) (b j) e)) ∧
      (∀ x ∈ (chartAt H (a j)).source, x ∈ Q.baseSet (Q.indexAt e) →
        ContDiffAt ℝ 1 α (toEuclidean (extChartAt I (a j) x))) ∧
      (∀ y, MetricCotangentH1Real.modelConjugation (α y) = α y) := by
  have hactual := ClassicalCutoffDirac4.exists_negative_pointwise_cutoff_equation
    g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
    j e ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he β u
  refine enrich_cutoff hactual ?_
  intro α hα hAE
  constructor
  · intro x hxc hxd
    exact CovectorH4LocalC1.continuous_representative_contDiffAt
      Q θ a₀ b₀ ha₀ hb₀ (a j) e x η.contMDiff hηa hηQ hxc hxd β.1 α hα hAE
  · exact CovectorH4ChartReality4.continuous_representative_real
      Q θ a₀ b₀ ha₀ hb₀ (a j) e η.contMDiff hηa hηQ β α hα hAE

end IndexTheory.Index.Spin4.ClassicalCutoffDiracC1_4

import IndexTheory.Index.SpinorRoughH4Chart4
import IndexTheory.Index.SpinorClassicalReferenceExpression4
import IndexTheory.Index.HermitianH3ActualContinuousChart
import IndexTheory.Index.SpinorZeroOrderH3Bound4
import IndexTheory.Index.SpinorMixedFrameSmoothness4
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 700000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.ClassicalCutoffDirac4
open Filter Set MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction

private theorem eliminate_reference {X : Type*} {P Q R S : X → Prop} {T : Prop}
    (h : ∃ x, P x ∧ Q x ∧ R x ∧ S x)
    (k : ∀ x, P x → Q x → R x → S x → T) : T := by
  obtain ⟨x,hp,hq,hr,hs⟩ := h
  exact k x hp hq hr hs

private theorem eliminate_pair {X : Type*} {P Q : X → Prop} {T : Prop}
    (h : ∃ x, P x ∧ Q x) (k : ∀ x, P x → Q x → T) : T := by
  obtain ⟨x,hp,hq⟩ := h
  exact k x hp hq

private theorem residual_ae {E F G A : Type*} [MeasurableSpace E]
    [AddGroup G] {μ : Measure E}
    {r r₀ s s₀ o o₀ : E → G} {f f₀ : E → F} {a a₀ : E → A}
    (B : E → A → F → G)
    (hr : r =ᵐ[μ] r₀) (hf : f =ᵐ[μ] f₀) (ha : a =ᵐ[μ] a₀)
    (hs : s =ᵐ[μ] s₀)
    (hout : o₀ =ᵐ[μ] fun y => r₀ y - s₀ y + B y (a₀ y) (f₀ y))
    (ho : o =ᵐ[μ] o₀) :
    (fun y => r y - s y + B y (a y) (f y)) =ᵐ[μ] o := by
  filter_upwards [hr,hf,ha,hs,hout,ho] with y h1 h2 h3 h4 h5 h6
  rw [h1,h2,h3,h4,h6]
  exact h5.symm

private theorem continuous_chart_value {X D E F : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [NormedAddCommGroup F] {μ : Measure E}
    {ev : D → X → E →ᵇ F} {P : D → Prop} {N : D → ℝ}
    {Q : X → Lp F 2 μ}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∃! T : D,
      P T ∧ (∀ u, (ev T u : E → F) =ᵐ[μ] (Q u : E → F)) ∧ N T ≤ K)
    (u : X) : ∃ f : E → F, Continuous f ∧ f =ᵐ[μ] (Q u : E → F) := by
  obtain ⟨_,_,T,⟨_,hAE,_⟩,_⟩ := h
  exact ⟨ev T u,(ev T u).continuous,hAE u⟩

private theorem continuous_reference {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} (v : Fin n → E) (B : Option (Fin n) → E → F →L[ℝ] G)
    (hB : ∀ i, Continuous (B i)) (f : E → F) (hf : ContDiff ℝ 2 f) :
    Continuous (fun y => (∑ i, B (some i) y (fderiv ℝ f y (v i))) + B none y (f y)) :=
  (continuous_finsetSum _ (fun i _ => (hB (some i)).clm_apply
    ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const))).add
    ((hB none).clm_apply hf.continuous)

private theorem chart_transport {X E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} (Q : X → Lp F 2 μ)
    {x y : X} (hxy : x = y) {f : E → F}
    (hf : f =ᵐ[μ] (Q x : E → F)) : f =ᵐ[μ] (Q y : E → F) := hxy ▸ hf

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
/-- Exact pointwise CUT-OFF equation for the actual named rough H4 Dirac
operator on an original H5 spinor. All continuous representatives are constructed
from original completions. The true negative cutoff symbol and i/2 are retained. -/
theorem exists_positive_pointwise_cutoff_equation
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
      r =ᵐ[volume] o ∧ Set.EqOn r o (mixedFrameDomain (C := C) g Q (a j) (b j) e) := by
  have hreference := ClassicalReferenceResidual4.exists_positive_H5_reference_expression (I := I) (C := C)
    (geometricForms (C := C) g q hm hq) g q (geometricForms_regularity (C := C) g q hm hq) ρ a b ha hb j ξ hξa hK hKΩ u
  refine eliminate_reference hreference ?_
  intro f hf hfv _ hrest
  have coeffChart := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
    (F := C4) (V := Q.complexCore.Fiber) I g θ a₀ b₀ ha₀ hb₀
    (a j) e η.contMDiff hηa hηQ (by simp)
  have hcoefficient := continuous_chart_value coeffChart
    (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g θ a₀ b₀ ha₀ hb₀ β.1)
  refine eliminate_pair hcoefficient ?_
  intro α hα hαAE
  have symbol := ZeroOrderH3Four.exists_unique_positiveCutoffSymbolH3
    (C := C) g q hm hq ρ a b ha hb (ξ * ρ j).contMDiff
  let S := symbol.choose_spec.2.choose
  have hS := symbol.choose_spec.2.choose_spec.1.2.2.2.1
  have symbolChart := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (a j) (b j) η.contMDiff hηa hηb (by simp)
  have hsymbolValue := continuous_chart_value symbolChart (S (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)))
  refine eliminate_pair hsymbolValue ?_
  intro s hs hsAE
  have hsL : s =ᵐ[volume] (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g (a j) (b j) η.contMDiff hηa hηb (positiveCutoffSymbolL2 g q hm hq (ξ * ρ j).contMDiff (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)) : EuStd → negativeSpinors) :=
    chart_transport (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g (a j) (b j) η.contMDiff hηa hηb)
      (hS (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u))) hsAE
  have outputChart := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) (by simp)
  have houtputValue := continuous_chart_value outputChart (RoughH4CompletedOperator4.positiveH4Dirac (C := C) Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β (HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u))
  refine eliminate_pair houtputValue ?_
  intro o ho hoAE
  let r : EuStd → negativeSpinors := (fun y => (∑ i, extendedPositiveCoefficient (geometricForms (C := C) g q hm hq) g q (a j) (b j) hK hKΩ (some i) y (fderiv ℝ f y (EuclideanSpace.single i 1))) + extendedPositiveCoefficient (geometricForms (C := C) g q hm hq) g q (a j) (b j) hK hKΩ none y (f y) - s y + (Complex.I / 2 : ℂ) • chiralSymbolPlus (chartMixedCovector (C := C) g Q q (a j) (b j) e y (α y)) (f y))
  have hfull := RoughH4Chart4.positive_cutoff_output_ae g q hm hq ρ a b ha hb
    Q θ a₀ b₀ ha₀ hb₀ (a j) (b j) e (ξ * ρ j) η (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
    hηa hηb hχQ hηQ hK hKΩ hχK he β (HermitianSectionH5.toH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u)
  have hrAE := residual_ae
    (fun y z v => (Complex.I / 2 : ℂ) • chiralSymbolPlus
      (chartMixedCovector (C := C) g Q q (a j) (b j) e y z) v)
    hrest.2.2.2.1 hfv hαAE hsL hfull hoAE
  have hrc : ContinuousOn r (mixedFrameDomain (C := C) g Q (a j) (b j) e) := by
    have href := hrest.1.continuous
    have hpot := ((contDiffOn_positiveMixedField g Q q hq (a j) (b j) e).continuousOn.clm_apply hα.continuousOn).clm_apply hf.continuous.continuousOn
    exact (href.continuousOn.sub hs.continuousOn).add hpot
  have hrO : r =ᵐ[(volume : Measure EuStd).restrict (mixedFrameDomain (C := C) g Q (a j) (b j) e)] o :=
    MeasureTheory.ae_restrict_of_ae hrAE
  exact ⟨f,α,s,o,hf,hα,hs,ho,hfv,hαAE,hsL,hoAE,hrAE,
    Measure.eqOn_open_of_ae_eq hrO (isOpen_mixedFrameDomain (C := C) g Q (a j) (b j) e) hrc ho.continuousOn⟩


/-- Exact pointwise CUT-OFF equation for the actual named rough H4 Dirac
operator on an original H5 spinor. All continuous representatives are constructed
from original completions. The true positive cutoff symbol and i/2 are retained. -/
theorem exists_negative_pointwise_cutoff_equation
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
      r =ᵐ[volume] o ∧ Set.EqOn r o (mixedFrameDomain (C := C) g Q (a j) (b j) e) := by
  have hreference := ClassicalReferenceResidual4.exists_negative_H5_reference_expression (I := I) (C := C)
    (geometricForms (C := C) g q hm hq) g q (geometricForms_regularity (C := C) g q hm hq) ρ a b ha hb j ξ hξa hK hKΩ u
  refine eliminate_reference hreference ?_
  intro f hf hfv _ hrest
  have coeffChart := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
    (F := C4) (V := Q.complexCore.Fiber) I g θ a₀ b₀ ha₀ hb₀
    (a j) e η.contMDiff hηa hηQ (by simp)
  have hcoefficient := continuous_chart_value coeffChart
    (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g θ a₀ b₀ ha₀ hb₀ β.1)
  refine eliminate_pair hcoefficient ?_
  intro α hα hαAE
  have symbol := ZeroOrderH3Four.exists_unique_negativeCutoffSymbolH3
    (C := C) g q hm hq ρ a b ha hb (ξ * ρ j).contMDiff
  let S := symbol.choose_spec.2.choose
  have hS := symbol.choose_spec.2.choose_spec.1.2.2.2.1
  have symbolChart := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (a j) (b j) η.contMDiff hηa hηb (by simp)
  have hsymbolValue := continuous_chart_value symbolChart (S (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (HermitianSectionH5.toH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)))
  refine eliminate_pair hsymbolValue ?_
  intro s hs hsAE
  have hsL : s =ᵐ[volume] (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g (a j) (b j) η.contMDiff hηa hηb (negativeCutoffSymbolL2 g q hm hq (ξ * ρ j).contMDiff (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)) : EuStd → positiveSpinors) :=
    chart_transport (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g (a j) (b j) η.contMDiff hηa hηb)
      (hS (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (HermitianSectionH5.toH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u))) hsAE
  have outputChart := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (a j) (b j) (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j)) (by simp)
  have houtputValue := continuous_chart_value outputChart (RoughH4CompletedOperator4.negativeH4Dirac (C := C) Q θ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β (HermitianSectionH5.toH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u))
  refine eliminate_pair houtputValue ?_
  intro o ho hoAE
  let r : EuStd → positiveSpinors := (fun y => (∑ i, extendedNegativeCoefficient (geometricForms (C := C) g q hm hq) g q (a j) (b j) hK hKΩ (some i) y (fderiv ℝ f y (EuclideanSpace.single i 1))) + extendedNegativeCoefficient (geometricForms (C := C) g q hm hq) g q (a j) (b j) hK hKΩ none y (f y) - s y + (Complex.I / 2 : ℂ) • chiralSymbolMinus (chartMixedCovector (C := C) g Q q (a j) (b j) e y (α y)) (f y))
  have hfull := RoughH4Chart4.negative_cutoff_output_ae g q hm hq ρ a b ha hb
    Q θ a₀ b₀ ha₀ hb₀ (a j) (b j) e (ξ * ρ j) η (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
    hηa hηb hχQ hηQ hK hKΩ hχK he β (HermitianSectionH5.toH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u)
  have hrAE := residual_ae
    (fun y z v => (Complex.I / 2 : ℂ) • chiralSymbolMinus
      (chartMixedCovector (C := C) g Q q (a j) (b j) e y z) v)
    hrest.2.2.2.1 hfv hαAE hsL hfull hoAE
  have hrc : ContinuousOn r (mixedFrameDomain (C := C) g Q (a j) (b j) e) := by
    have href := hrest.1.continuous
    have hpot := ((contDiffOn_negativeMixedField g Q q hq (a j) (b j) e).continuousOn.clm_apply hα.continuousOn).clm_apply hf.continuous.continuousOn
    exact (href.continuousOn.sub hs.continuousOn).add hpot
  have hrO : r =ᵐ[(volume : Measure EuStd).restrict (mixedFrameDomain (C := C) g Q (a j) (b j) e)] o :=
    MeasureTheory.ae_restrict_of_ae hrAE
  exact ⟨f,α,s,o,hf,hα,hs,ho,hfv,hαAE,hsL,hoAE,hrAE,
    Measure.eqOn_open_of_ae_eq hrO (isOpen_mixedFrameDomain (C := C) g Q (a j) (b j) e) hrc ho.continuousOn⟩

end IndexTheory.Index.Spin4.ClassicalCutoffDirac4

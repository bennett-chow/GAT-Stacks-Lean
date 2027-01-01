import IndexTheory.Index.SpinorClassicalCutoffDirac4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 700000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.ClassicalCutoffKernel4
open Filter Set MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
private theorem kernel_enrich {E G X F A S : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [NormedAddCommGroup G] [Zero X]
    {μ : Measure E} [Measure.IsOpenPosMeasure μ]
    {Ω : Set E} (hΩ : IsOpen Ω) {L : X → Lp G 2 μ} (hL : L 0 = 0) {x : X}
    {P1 P5 : F → Prop} {P2 P6 : A → Prop} {P3 P7 : S → Prop}
    {r : F → A → S → E → G}
    (h : ∃ f a s o, P1 f ∧ P2 a ∧ P3 s ∧ Continuous o ∧
      P5 f ∧ P6 a ∧ P7 s ∧ o =ᵐ[μ] (L x : E → G) ∧
      r f a s =ᵐ[μ] o ∧ Set.EqOn (r f a s) o Ω) (hx : x = 0) :
    ∃ f a s o, (P1 f ∧ P2 a ∧ P3 s ∧ Continuous o ∧
      P5 f ∧ P6 a ∧ P7 s ∧ o =ᵐ[μ] (L x : E → G) ∧
      r f a s =ᵐ[μ] o ∧ Set.EqOn (r f a s) o Ω) ∧
      r f a s =ᵐ[μ] 0 ∧ Set.EqOn (r f a s) 0 Ω ∧ MemLp (r f a s) 2 μ := by
  obtain ⟨f,a,s,o,hall⟩ := h
  have ho := hall.2.2.2.1
  have hoAE := hall.2.2.2.2.2.2.2.1
  have hr := hall.2.2.2.2.2.2.2.2.1
  have hp := hall.2.2.2.2.2.2.2.2.2
  have hout : (L x : E → G) =ᵐ[μ] 0 := by
    rw [hx,hL]
    exact Lp.coeFn_zero G 2 μ
  have hozero := hoAE.trans hout
  have hpoint : Set.EqOn o 0 Ω := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae hozero) hΩ ho.continuousOn continuous_const.continuousOn
  have hrzero := hr.trans hozero
  exact ⟨f,a,s,o,hall,hrzero,fun y hy => (hp hy).trans (hpoint hy),
    (memLp_congr_ae hrzero).mpr (MemLp.zero : MemLp (0 : E → G) 2 μ)⟩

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
abbrev exists_positive_kernel_cutoff_residual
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
    (u : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  kernel_enrich (L := fun v => chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g (a j) (b j)
        (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
        (tsupport_mul_subset_right.trans (hb j))
        (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v))
    (isOpen_mixedFrameDomain (C := C) g Q (a j) (b j) e)
    (by simp only [map_zero])
    (ClassicalCutoffDirac4.exists_positive_pointwise_cutoff_equation
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
      j e ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he β u)

abbrev exists_negative_kernel_cutoff_residual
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
    (u : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  kernel_enrich (L := fun v => chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g (a j) (b j)
        (ξ * ρ j).contMDiff (tsupport_mul_subset_right.trans (ha j))
        (tsupport_mul_subset_right.trans (hb j))
        (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v))
    (isOpen_mixedFrameDomain (C := C) g Q (a j) (b j) e)
    (by simp only [map_zero])
    (ClassicalCutoffDirac4.exists_negative_pointwise_cutoff_equation
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
      j e ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he β u)

end IndexTheory.Index.Spin4.ClassicalCutoffKernel4

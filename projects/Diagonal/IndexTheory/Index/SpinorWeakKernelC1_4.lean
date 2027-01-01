import IndexTheory.Index.CutoffReciprocal4
import IndexTheory.Index.CovectorH4LocalC1
import IndexTheory.Index.CovectorH4ChartReality4
import IndexTheory.Index.SpinorRoughPotentialC1_4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 700000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.WeakKernelC1_4

private theorem enrich_kernel {V F A S O E : Type*}
    {P Q : V → Prop} {R : V → F → A → S → O → Prop}
    {L T : V → F → A → S → O → Set E → Prop} {Z : A → Prop}
    (h : ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U, L v f a s o U ∧ T v f a s o U)
    (hz : ∀ v f a s o, R v f a s o → Z a) :
    ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U, L v f a s o U ∧ T v f a s o U ∧ Z a := by
  obtain ⟨v,hp,hq,f,a,s,o,hr,U,hU,ht⟩ := h
  exact ⟨v,hp,hq,f,a,s,o,hr,U,hU,ht,hz v f a s o hr⟩

open Bundle Filter Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionChartAE
open WeakLocalization4 VariationCompact4 VariationWeitzenbock4 ZeroOrderH1Four ChartCoefficients4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open CutoffSymbolChart4 CutoffPrincipal4 MixedFrameCutoffVariation4 MixedFrameSmoothness4
open MetricComplexCotangent
open FirstOrderGraphMollification ReciprocalFirstOrder
variable {κ : Type*} (Q : MetricCoframeCover g κ)


open HermitianSectionH1 BundleDiracComposition4 MetricCotangentH4Real
open SpinorVariationH3Bound4
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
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

/-- Preserve the entire original-H1 kernel recovery tuple and enrich the SAME
coefficient witness with local C1, reality, and actual normalized zeroth matrices. -/
abbrev exists_positive_weak_kernel_uncut_C1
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
    (u : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.positiveH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0) :=
  enrich_kernel
    (CutoffReciprocal4.exists_positive_weak_kernel_uncut
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
      j e ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he β u hu)
    (fun _ _ α _ _ hall => by
      have hraw := hall.1
      have hα := hraw.2.1
      have hAE := hraw.2.2.2.2.2.1
      have hC1 : ∀ x ∈ (chartAt H (a j)).source, x ∈ Q.baseSet (Q.indexAt e) →
          ContDiffAt ℝ 1 α (toEuclidean (extChartAt I (a j) x)) := by
        intro x hxc hxd
        exact CovectorH4LocalC1.continuous_representative_contDiffAt
          Q θ a₀ b₀ ha₀ hb₀ (a j) e x η.contMDiff hηa hηQ hxc hxd β.1 α hα hAE
      have hreal := CovectorH4ChartReality4.continuous_representative_real
        Q θ a₀ b₀ ha₀ hb₀ (a j) e η.contMDiff hηa hηQ β α hα hAE
      have hpot := RoughPotentialC1_4.positive_potential_contDiffOn
        g Q q hq θ a₀ b₀ ha₀ hb₀ (a j) (b j) e η.contMDiff hηa hηQ β α hα hAE
      have hext := RoughPotentialC1_4.positive_zeroth_contDiffOn
        g Q q hq θ a₀ b₀ ha₀ hb₀ (a j) (b j) e η.contMDiff hηa hηQ β α hα hAE hm hK hKΩ
      have hzero := ((contDiffOn_positiveZerothCoefficient
        (geometricForms (C := C) g q hm hq) g q
        (geometricForms_regularity (C := C) g q hm hq) (a j) (b j)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).mono
        (show mixedFrameDomain (C := C) g Q (a j) (b j) e ⊆
          chartCoefficientDomain (C := C) (a j) (b j) from fun y hy =>
            (mem_chartCoefficientDomain (C := C) (a j) (b j) y).mpr
              ⟨((mem_mixedFrameDomain (C := C) g Q (a j) (b j) e y).mp hy).1,
                ((mem_mixedFrameDomain (C := C) g Q (a j) (b j) e y).mp hy).2.1⟩)
      exact And.intro hC1 (And.intro hreal (And.intro hpot (And.intro hext (hzero.add hpot)))))

/-- Preserve the entire original-H1 kernel recovery tuple and enrich the SAME
coefficient witness with local C1, reality, and actual normalized zeroth matrices. -/
abbrev exists_negative_weak_kernel_uncut_C1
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
    (u : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.negativeH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0) :=
  enrich_kernel
    (CutoffReciprocal4.exists_negative_weak_kernel_uncut
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
      j e ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he β u hu)
    (fun _ _ α _ _ hall => by
      have hraw := hall.1
      have hα := hraw.2.1
      have hAE := hraw.2.2.2.2.2.1
      have hC1 : ∀ x ∈ (chartAt H (a j)).source, x ∈ Q.baseSet (Q.indexAt e) →
          ContDiffAt ℝ 1 α (toEuclidean (extChartAt I (a j) x)) := by
        intro x hxc hxd
        exact CovectorH4LocalC1.continuous_representative_contDiffAt
          Q θ a₀ b₀ ha₀ hb₀ (a j) e x η.contMDiff hηa hηQ hxc hxd β.1 α hα hAE
      have hreal := CovectorH4ChartReality4.continuous_representative_real
        Q θ a₀ b₀ ha₀ hb₀ (a j) e η.contMDiff hηa hηQ β α hα hAE
      have hpot := RoughPotentialC1_4.negative_potential_contDiffOn
        g Q q hq θ a₀ b₀ ha₀ hb₀ (a j) (b j) e η.contMDiff hηa hηQ β α hα hAE
      have hext := RoughPotentialC1_4.negative_zeroth_contDiffOn
        g Q q hq θ a₀ b₀ ha₀ hb₀ (a j) (b j) e η.contMDiff hηa hηQ β α hα hAE hm hK hKΩ
      have hzero := ((contDiffOn_negativeZerothCoefficient
        (geometricForms (C := C) g q hm hq) g q
        (geometricForms_regularity (C := C) g q hm hq) (a j) (b j)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).mono
        (show mixedFrameDomain (C := C) g Q (a j) (b j) e ⊆
          chartCoefficientDomain (C := C) (a j) (b j) from fun y hy =>
            (mem_chartCoefficientDomain (C := C) (a j) (b j) y).mpr
              ⟨((mem_mixedFrameDomain (C := C) g Q (a j) (b j) e y).mp hy).1,
                ((mem_mixedFrameDomain (C := C) g Q (a j) (b j) e y).mp hy).2.1⟩)
      exact And.intro hC1 (And.intro hreal (And.intro hpot (And.intro hext (hzero.add hpot)))))

end IndexTheory.Index.Spin4.WeakKernelC1_4

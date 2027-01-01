import IndexTheory.Index.KernelUncutNeighborhood4
import IndexTheory.Index.SpinorWeakKernelC1_4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.KernelUncutC1Neighborhood4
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

open CutoffReciprocal4

open CutoffSymbolChart4
open DifferentialGeometry.Analysis.Sobolev.Chart HermitianSectionChartAE KernelUncutNeighborhood4
omit [BoundarylessManifold I M] in
private theorem coefficient_localL2_ae (c r d : M) {χ η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηc : tsupport η ⊆ (chartAt H c).source)
    (hηQ : tsupport η ⊆ Q.baseSet (Q.indexAt d))
    (he : ∀ x ∈ tsupport χ, η x = 1)
    {u : L2Space (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g)} (α : EuStd → C4)
    (hAE : α =ᵐ[volume] (chartL2 (F := C4) (V := Q.complexCore.Fiber)
      I g c d hη hηc hηQ
      u : EuStd → C4)) :
    ∀ᵐ y ∂(volume : Measure EuStd), y ∈ nonzeroCutoffDomain (C := C) (χ := χ) c r →
      α y = HermitianSectionLocalL2.localL2 (F := C4) (V := Q.complexCore.Fiber)
        I (riemannianVolumeMeasure I M g) d
        u (chartInverse (I := I) c y) := by
  filter_upwards [hAE,chartL2_ae (F := C4) (V := Q.complexCore.Fiber)
    I g c d hη hηc hηQ
    u] with y hay hraw
  intro hy
  have ht : y ∈ chartTargetEuclid (I := I) c := by
    rcases hy.1 with ⟨z,hz,rfl⟩
    exact ⟨z,hz.1,rfl⟩
  rw [pushed_apply_of_mem I c _ ht] at hraw
  change _ = η (chartInverse (I := I) c y) • _ at hraw
  rw [hay,hraw,he _ (subset_tsupport χ hy.2),one_smul]
  rfl

omit [BoundarylessManifold I M] in
/-- The SAME continuous coefficient chart is the original uncut local L2
coefficient wherever the spinor cutoff is genuinely nonzero. Only the actual
outer-cutoff plateau is used. -/
theorem coefficient_uncut_chart_ae (c r d : M) {χ η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηc : tsupport η ⊆ (chartAt H c).source)
    (hηQ : tsupport η ⊆ Q.baseSet (Q.indexAt d))
    (he : ∀ x ∈ tsupport χ, η x = 1)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀) (α : EuStd → C4)
    (hAE : α =ᵐ[volume] (chartL2 (F := C4) (V := Q.complexCore.Fiber)
      I g c d hη hηc hηQ
      (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber)
        I g θ a₀ b₀ ha₀ hb₀ β.1) : EuStd → C4)) :
    ∀ᵐ y ∂(volume : Measure EuStd), y ∈ nonzeroCutoffDomain (C := C) (χ := χ) c r →
      α y = HermitianSectionLocalL2.localL2 (F := C4) (V := Q.complexCore.Fiber)
        I (riemannianVolumeMeasure I M g) d
        (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber)
          I g θ a₀ b₀ ha₀ hb₀ β.1) (chartInverse (I := I) c y) := by
  exact coefficient_localL2_ae (C := C) g Q c r d hη hηc hηQ he α hAE

private theorem enrich_alpha {V F A S O E : Type*}
    {P Q : V → Prop} {R : V → F → A → S → O → Prop}
    {L T : V → F → A → S → O → Set E → Prop} {Z Z' : A → Prop}
    (h : ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U, L v f a s o U ∧ T v f a s o U ∧ Z a)
    (hz : ∀ v f a s o, R v f a s o → Z' a) :
    ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U, L v f a s o U ∧ T v f a s o U ∧ Z a ∧ Z' a := by
  obtain ⟨v,hp,hq,f,a,s,o,hr,U,hU,ht,hz0⟩ := h
  exact ⟨v,hp,hq,f,a,s,o,hr,U,hU,ht,hz0,hz v f a s o hr⟩

private theorem enrich_cutoffs {J X Y : Type*} {P : J → X → Y → Prop}
    {T : ∀ j x y, P j x y → Prop}
    (h : ∃ j x y, P j x y) (ht : ∀ j x y (hp : P j x y), T j x y hp) :
    ∃ j x y, ∃ hp : P j x y, T j x y hp := by
  obtain ⟨j,x,y,hp⟩ := h
  exact ⟨j,x,y,hp,ht j x y hp⟩

/-- At each genuine manifold point, actual geometry chooses a nonzero-cutoff
neighborhood and the original H1 kernel supplies its SAME faithful H5 lift
and complete reciprocal buffer witness, SAME locally C1 real coefficient and
C1 normalized potential, with uncut original coefficient AE identity.
No chart/cutoff/lift/regularity premise is added. -/
abbrev exists_positive_weak_kernel_uncut_C1_neighborhood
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
    (p : M)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.positiveH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0) :=
  enrich_cutoffs (CommonDiracChartCutoffs4.exists_common_cutoffs (C := C) g Q ρ a b ha hb p)
    (fun j ξ η hgeo => by
      let hξa := hgeo.2.2.1
      let hχp := hgeo.2.2.2.2.2.1
      let hχa := hgeo.2.2.2.2.2.2.1
      let hχb := hgeo.2.2.2.2.2.2.2.1
      let hχQ := hgeo.2.2.2.2.2.2.2.2.1
      let hηa := hgeo.2.2.2.2.2.2.2.2.2.1
      let hηb := hgeo.2.2.2.2.2.2.2.2.2.2.1
      let hηQ := hgeo.2.2.2.2.2.2.2.2.2.2.2.1
      let he := hgeo.2.2.2.2.2.2.2.2.2.2.2.2.1
      let hcompact := hgeo.2.2.2.2.2.2.2.2.2.2.2.2.2
      let hK := hcompact.choose_spec.1
      let hKΩ := hcompact.choose_spec.2.1
      let hχK := hcompact.choose_spec.2.2
      have hpoint := chart_point_mem_nonzeroCutoffDomain (C := C) (a j) (b j) p hχa hχb hχp
      have hneighborhood := (isOpen_nonzeroCutoffDomain (C := C)
        (ξ * ρ j).contMDiff (a j) (b j)).mem_nhds hpoint
      have hkernel := WeakKernelC1_4.exists_positive_weak_kernel_uncut_C1
        g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
        j p ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he.self_of_nhdsSet β u hu
      have henriched := enrich_alpha hkernel
        (fun _ _ α _ _ hall => coefficient_uncut_chart_ae (C := C)
          g Q θ a₀ b₀ ha₀ hb₀ (a j) (b j) p η.contMDiff hηa hηQ
          he.self_of_nhdsSet β α hall.1.2.2.2.2.2.1)
      exact And.intro hneighborhood henriched)

/-- At each genuine manifold point, actual geometry chooses a nonzero-cutoff
neighborhood and the original H1 kernel supplies its SAME faithful H5 lift
and complete reciprocal buffer witness, SAME locally C1 real coefficient and
C1 normalized potential, with uncut original coefficient AE identity.
No chart/cutoff/lift/regularity premise is added. -/
abbrev exists_negative_weak_kernel_uncut_C1_neighborhood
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
    (p : M)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.negativeH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0) :=
  enrich_cutoffs (CommonDiracChartCutoffs4.exists_common_cutoffs (C := C) g Q ρ a b ha hb p)
    (fun j ξ η hgeo => by
      let hξa := hgeo.2.2.1
      let hχp := hgeo.2.2.2.2.2.1
      let hχa := hgeo.2.2.2.2.2.2.1
      let hχb := hgeo.2.2.2.2.2.2.2.1
      let hχQ := hgeo.2.2.2.2.2.2.2.2.1
      let hηa := hgeo.2.2.2.2.2.2.2.2.2.1
      let hηb := hgeo.2.2.2.2.2.2.2.2.2.2.1
      let hηQ := hgeo.2.2.2.2.2.2.2.2.2.2.2.1
      let he := hgeo.2.2.2.2.2.2.2.2.2.2.2.2.1
      let hcompact := hgeo.2.2.2.2.2.2.2.2.2.2.2.2.2
      let hK := hcompact.choose_spec.1
      let hKΩ := hcompact.choose_spec.2.1
      let hχK := hcompact.choose_spec.2.2
      have hpoint := chart_point_mem_nonzeroCutoffDomain (C := C) (a j) (b j) p hχa hχb hχp
      have hneighborhood := (isOpen_nonzeroCutoffDomain (C := C)
        (ξ * ρ j).contMDiff (a j) (b j)).mem_nhds hpoint
      have hkernel := WeakKernelC1_4.exists_negative_weak_kernel_uncut_C1
        g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
        j p ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he.self_of_nhdsSet β u hu
      have henriched := enrich_alpha hkernel
        (fun _ _ α _ _ hall => coefficient_uncut_chart_ae (C := C)
          g Q θ a₀ b₀ ha₀ hb₀ (a j) (b j) p η.contMDiff hηa hηQ
          he.self_of_nhdsSet β α hall.1.2.2.2.2.2.1)
      exact And.intro hneighborhood henriched)

end IndexTheory.Index.Spin4.KernelUncutC1Neighborhood4
#lint- only unusedArguments simpNF synTaut

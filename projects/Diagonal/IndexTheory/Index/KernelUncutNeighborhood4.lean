import IndexTheory.Index.CutoffReciprocal4
import IndexTheory.Index.CommonDiracChartCutoffs4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.KernelUncutNeighborhood4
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
private theorem enrich_cutoffs {J X Y : Type*} {P : J → X → Y → Prop}
    {T : ∀ j x y, P j x y → Prop}
    (h : ∃ j x y, P j x y) (ht : ∀ j x y (hp : P j x y), T j x y hp) :
    ∃ j x y, ∃ hp : P j x y, T j x y hp := by
  obtain ⟨j,x,y,hp⟩ := h
  exact ⟨j,x,y,hp,ht j x y hp⟩

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
/-- A genuinely nonzero cutoff point lies in its actual coordinate domain. -/
theorem chart_point_mem_nonzeroCutoffDomain (a b p : M) {χ : M → ℝ}
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ C.baseSet (C.indexAt b)) (hp : χ p ≠ 0) :
    toEuclidean (extChartAt I a p) ∈ nonzeroCutoffDomain (C := C) (χ := χ) a b := by
  have ht := subset_tsupport χ hp
  have hpa : p ∈ (extChartAt I a).source := by
    simpa only [extChartAt_source] using ha ht
  have hi : chartInverse (I := I) a (toEuclidean (extChartAt I a p)) = p := by
    simp only [chartInverse, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I a).left_inv hpa]
  refine ⟨(mem_chartCoefficientDomain (C := C) a b _).mpr ⟨?_,?_⟩,?_⟩
  · simpa only [ContinuousLinearEquiv.symm_apply_apply] using (extChartAt I a).map_source hpa
  · rw [hi]
    exact hb ht
  · change χ (chartInverse (I := I) a (toEuclidean (extChartAt I a p))) ≠ 0
    rwa [hi]

/-- At each genuine manifold point, actual geometry chooses a nonzero-cutoff
neighborhood and the original H1 kernel supplies its SAME faithful H5 lift
and complete reciprocal buffer witness. No chart/cutoff/lift premise is added. -/
abbrev exists_positive_weak_kernel_uncut_neighborhood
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
      have hkernel := exists_positive_weak_kernel_uncut
        g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
        j p ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he.self_of_nhdsSet β u hu
      exact And.intro hneighborhood hkernel)

/-- At each genuine manifold point, actual geometry chooses a nonzero-cutoff
neighborhood and the original H1 kernel supplies its SAME faithful H5 lift
and complete reciprocal buffer witness. No chart/cutoff/lift premise is added. -/
abbrev exists_negative_weak_kernel_uncut_neighborhood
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
      have hkernel := exists_negative_weak_kernel_uncut
        g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
        j p ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he.self_of_nhdsSet β u hu
      exact And.intro hneighborhood hkernel)

end IndexTheory.Index.Spin4.KernelUncutNeighborhood4
#lint- only unusedArguments simpNF synTaut

import IndexTheory.Index.SpinorMixedFrameCutoffVariation4
import IndexTheory.Index.SpinorChartCoefficientExtension4
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.Spin4.MixedFrameSmoothness4
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open MetricComplexCotangent MixedFrameCotangent MixedFrameCutoffVariation4 ChartCoefficients4
open BundleCliffordCompatibility4
open HermitianSectionL2 HermitianSectionChartL2 VariationCompact4 VariationWeitzenbock4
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
  {ι κ : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (Q : MetricCoframeCover g κ)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The genuine common base/cotangent/spin overlap in the original EuStd coordinates. -/
def mixedFrameDomain (c b d : M) : Set EuStd :=
  toEuclidean '' ((extChartAt I c).target ∩
    (extChartAt I c).symm ⁻¹' (C.baseSet (C.indexAt b) ∩ Q.baseSet (Q.indexAt d)))

omit [I.Boundaryless] in
theorem mem_mixedFrameDomain (c b d : M) (y : EuStd) :
    y ∈ mixedFrameDomain (C := C) g Q c b d ↔
      toEuclidean.symm y ∈ (extChartAt I c).target ∧
      chartInverse (I := I) c y ∈ C.baseSet (C.indexAt b) ∧
      chartInverse (I := I) c y ∈ Q.baseSet (Q.indexAt d) := by
  constructor
  · rintro ⟨z, ⟨hz,hb,hQ⟩, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply,
      chartInverse, Set.mem_preimage] using And.intro hz (And.intro hb hQ)
  · rintro ⟨hz,hb,hQ⟩
    exact ⟨toEuclidean.symm y, ⟨hz,hb,hQ⟩, toEuclidean.apply_symm_apply y⟩

theorem isOpen_mixedFrameDomain (c b d : M) :
    IsOpen (mixedFrameDomain (C := C) g Q c b d) := by
  apply toEuclidean.isOpenMap
  exact (continuousOn_extChartAt_symm c).isOpen_inter_preimage
    (isOpen_extChartAt_target c) ((C.isOpen_baseSet _).inter (Q.isOpen_baseSet _))

omit [I.Boundaryless] in
include hq in
theorem contMDiffOn_mixedCovectorMap (i : ι) (k : κ) :
    ContMDiffOn I 𝓘(ℝ,C4 →L[ℝ] E4) ∞
      (fun x => mixedCovectorMap (Q.coframe k x) (q i x))
      (C.baseSet i ∩ Q.baseSet k) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_clm_of_pointwise
  intro z
  have heq : (fun x => mixedCovectorMap (Q.coframe k x) (q i x) z) =
      fun x => WithLp.toLp 2 (fun j : Fin 4 => ∑ l : Fin 4,
        ((Q.coframe k x).toContinuousLinearEquiv g
          (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1))) l * (z l).re) := by
    funext y
    ext j
    exact mixedCovectorMap_apply_sum (Q.coframe k y) (q i y) z j
  rw [heq]
  apply PiLp.contDiff_toLp.contMDiff.contMDiffAt.comp x
  apply contMDiffAt_pi_space.mpr
  intro j
  apply ContMDiffAt.sum
  intro l _
  have hT := contMDiffAt_metricCoframe_section g (Q.coframe k) (Q.isOpen_baseSet k)
    (Q.contMDiffOn_inverse k) hx.2
    ((hq i (EuclideanSpace.single j 1)).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx.1))
  exact ((EuclideanSpace.proj l).contDiff.contMDiff.contMDiffAt.comp x hT).mul contMDiffAt_const

include hq in
/-- Spatial smoothness is derived from the two actual independent coframe fields. -/
theorem contDiffOn_chartMixedCovector (c b d : M) :
    ContDiffOn ℝ ∞ (chartMixedCovector (C := C) g Q q c b d)
      (mixedFrameDomain (C := C) g Q c b d) := by
  intro y hy
  obtain ⟨hz,hb,hQ⟩ := (mem_mixedFrameDomain (C := C) g Q c b d y).mp hy
  have hi := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := c)).contMDiffAt
    ((isOpen_extChartAt_target c).mem_nhds hz)
  have hf := (contMDiffOn_mixedCovectorMap g Q q hq (C.indexAt b) (Q.indexAt d)).contMDiffAt
    (((C.isOpen_baseSet _).inter (Q.isOpen_baseSet _)).mem_nhds ⟨hb,hQ⟩)
  have hf' : ContDiffAt ℝ ∞
      ((fun x => mixedCovectorMap (Q.coframe (Q.indexAt d) x) (q (C.indexAt b) x)) ∘
        (extChartAt I c).symm) (toEuclidean.symm y) :=
    (hf.comp (toEuclidean.symm y) hi).contDiffAt
  exact (hf'.comp y toEuclidean.symm.contDiff.contDiffAt).contDiffWithinAt

/-- Fixed real-bilinear coefficient field, with the genuine half-determinant factor. -/
def positiveMixedField (c b d : M) (y : EuStd) :
    C4 →L[ℝ] (positiveSpinors →L[ℝ] negativeSpinors) :=
  (Complex.I / 2 : ℂ) • positiveCliffordAction.comp (chartMixedCovector (C := C) g Q q c b d y)

/-- The opposite fixed real-bilinear coefficient field on the original fibers. -/
def negativeMixedField (c b d : M) (y : EuStd) :
    C4 →L[ℝ] (negativeSpinors →L[ℝ] positiveSpinors) :=
  (Complex.I / 2 : ℂ) • negativeCliffordAction.comp (chartMixedCovector (C := C) g Q q c b d y)

omit [I.Boundaryless] in
theorem positiveMixedField_apply (c b d : M) (y : EuStd) (z : C4) (v : positiveSpinors) :
    positiveMixedField (C := C) g Q q c b d y z v =
      (Complex.I / 2 : ℂ) • chiralSymbolPlus (chartMixedCovector (C := C) g Q q c b d y z) v := rfl

omit [I.Boundaryless] in
theorem negativeMixedField_apply (c b d : M) (y : EuStd) (z : C4) (v : negativeSpinors) :
    negativeMixedField (C := C) g Q q c b d y z v =
      (Complex.I / 2 : ℂ) • chiralSymbolMinus (chartMixedCovector (C := C) g Q q c b d y z) v := rfl

include hq in
theorem contDiffOn_positiveMixedField (c b d : M) :
    ContDiffOn ℝ ∞ (positiveMixedField (C := C) g Q q c b d)
      (mixedFrameDomain (C := C) g Q c b d) := by
  intro y hy
  exact (contDiffWithinAt_const.clm_comp
    (contDiffOn_chartMixedCovector g Q q hq c b d y hy)).const_smul (Complex.I / 2 : ℂ)

include hq in
theorem contDiffOn_negativeMixedField (c b d : M) :
    ContDiffOn ℝ ∞ (negativeMixedField (C := C) g Q q c b d)
      (mixedFrameDomain (C := C) g Q c b d) := by
  intro y hy
  exact (contDiffWithinAt_const.clm_comp
    (contDiffOn_chartMixedCovector g Q q hq c b d y hy)).const_smul (Complex.I / 2 : ℂ)

include hq in
/-- Both compact smooth fields are constructed from the same cutoff, before any
coefficient or spinor. Their germs agree with the actual geometric fields on K. -/
theorem exists_compact_mixed_fields (c b d : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ mixedFrameDomain (C := C) g Q c b d) :
    ∃ (Zp : EuStd → C4 →L[ℝ] (positiveSpinors →L[ℝ] negativeSpinors))
      (Zm : EuStd → C4 →L[ℝ] (negativeSpinors →L[ℝ] positiveSpinors)),
      ContDiff ℝ ∞ Zp ∧ HasCompactSupport Zp ∧
      ContDiff ℝ ∞ Zm ∧ HasCompactSupport Zm ∧
      tsupport Zp ⊆ mixedFrameDomain (C := C) g Q c b d ∧
      tsupport Zm ⊆ mixedFrameDomain (C := C) g Q c b d ∧
      Zp =ᶠ[𝓝ˢ K] positiveMixedField (C := C) g Q q c b d ∧
      Zm =ᶠ[𝓝ˢ K] negativeMixedField (C := C) g Q q c b d := by
  let hΩ := isOpen_mixedFrameDomain (C := C) g Q c b d
  refine ⟨CoefficientExtension.compactExtension hK hΩ hKΩ (positiveMixedField (C := C) g Q q c b d),
    CoefficientExtension.compactExtension hK hΩ hKΩ (negativeMixedField (C := C) g Q q c b d),
    CoefficientExtension.contDiff_compactExtension hK hΩ hKΩ (contDiffOn_positiveMixedField g Q q hq c b d),
    CoefficientExtension.hasCompactSupport_compactExtension hK hΩ hKΩ _,
    CoefficientExtension.contDiff_compactExtension hK hΩ hKΩ (contDiffOn_negativeMixedField g Q q hq c b d),
    CoefficientExtension.hasCompactSupport_compactExtension hK hΩ hKΩ _,
    CoefficientExtension.tsupport_compactExtension_subset hK hΩ hKΩ _,
    CoefficientExtension.tsupport_compactExtension_subset hK hΩ hKΩ _,
    CoefficientExtension.compactExtension_eventuallyEq hK hΩ hKΩ _,
    CoefficientExtension.compactExtension_eventuallyEq hK hΩ hKΩ _⟩

variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  (hm : MatchesMetricCoframes (C := C) g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem compact_cutoff_image (c b d : M) (χ : M → ℝ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχC : tsupport χ ⊆ C.baseSet (C.indexAt b))
    (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt d)) :
    IsCompact ((fun x => toEuclidean (extChartAt I c x)) '' tsupport χ) ∧
      ((fun x => toEuclidean (extChartAt I c x)) '' tsupport χ) ⊆
        mixedFrameDomain (C := C) g Q c b d := by
  constructor
  · simpa only [Set.image_image] using
      ((image_extChartAt_compact_subset_target_of_subset (I := I)
        (isClosed_tsupport χ).isCompact hχc).1).image toEuclidean.continuous
  · rintro y ⟨x,hx,rfl⟩
    apply (mem_mixedFrameDomain (C := C) g Q c b d _).mpr
    have hxs : x ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hχc hx
    simp only [ContinuousLinearEquiv.symm_apply_apply, chartInverse, (extChartAt I c).left_inv hxs]
    exact ⟨(extChartAt I c).map_source hxs,hχC hx,hχQ hx⟩

/-- A fixed pair of compact smooth bilinear fields gives the WHOLE Euclidean
cutoff variation for every original coefficient and both spinor families.
Outside the cutoff image the spinor coordinate vanishes before any differentiation. -/
theorem exists_compact_nested_variation_fields (c b d : M) (χ η : M → ℝ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχC : tsupport χ ⊆ C.baseSet (C.indexAt b))
    (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt d))
    (hηone : ∀ x ∈ tsupport χ, η x = 1) :
    ∃ (Zp : EuStd → C4 →L[ℝ] (positiveSpinors →L[ℝ] negativeSpinors))
      (Zm : EuStd → C4 →L[ℝ] (negativeSpinors →L[ℝ] positiveSpinors)),
      ContDiff ℝ ∞ Zp ∧ HasCompactSupport Zp ∧
      ContDiff ℝ ∞ Zm ∧ HasCompactSupport Zm ∧
      ∀ β : SmoothRealOneForm (I := I) (M := M),
      (∀ s : PositiveSmoothL2 C g,
        chartCoordinatesLinear I c b χ (toSection I _ (positiveVariationSmooth g q hm hq β s)) =
          fun y => Zp y (chartCoordinatesLinear I c d η (Q.fromRealForm β) y)
            (chartCoordinatesLinear I c b χ (toSection I _ s) y)) ∧
      (∀ s : NegativeSmoothL2 C g,
        chartCoordinatesLinear I c b χ (toSection I _ (negativeVariationSmooth g q hm hq β s)) =
          fun y => Zm y (chartCoordinatesLinear I c d η (Q.fromRealForm β) y)
            (chartCoordinatesLinear I c b χ (toSection I _ s) y)) := by
  obtain ⟨hK,hKΩ⟩ := compact_cutoff_image (C := C) g Q c b d χ hχc hχC hχQ
  obtain ⟨Zp,Zm,hp,hpc,hm',hmc,_hps,_hms,hpe,hme⟩ :=
    exists_compact_mixed_fields g Q q hq c b d hK hKΩ
  refine ⟨Zp,Zm,hp,hpc,hm',hmc,fun β => ⟨?_,?_⟩⟩
  · intro s
    rw [positive_nested_cutoff_identity g Q q hm hq β c b d χ η hχC hχQ hηone s]
    funext y
    by_cases hy : y ∈ (fun x => toEuclidean (extChartAt I c x)) '' tsupport χ
    · rw [hpe.self_of_nhdsSet hy]
      rfl
    · have hu : chartCoordinatesLinear I c b χ (toSection I _ s) y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hx => hy
          (pushed_tsupport_subset I c (isClosed_tsupport χ).isCompact hχc
            (cutoffCoordinates_tsupport I b χ (toSection I _ s)) hx))
      rw [hu,map_zero,map_zero,smul_zero]
  · intro s
    rw [negative_nested_cutoff_identity g Q q hm hq β c b d χ η hχC hχQ hηone s]
    funext y
    by_cases hy : y ∈ (fun x => toEuclidean (extChartAt I c x)) '' tsupport χ
    · rw [hme.self_of_nhdsSet hy]
      rfl
    · have hu : chartCoordinatesLinear I c b χ (toSection I _ s) y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hx => hy
          (pushed_tsupport_subset I c (isClosed_tsupport χ).isCompact hχc
            (cutoffCoordinates_tsupport I b χ (toSection I _ s)) hx))
      rw [hu,map_zero,map_zero,smul_zero]

end IndexTheory.Index.Spin4.MixedFrameSmoothness4
#lint- only unusedArguments simpNF synTaut

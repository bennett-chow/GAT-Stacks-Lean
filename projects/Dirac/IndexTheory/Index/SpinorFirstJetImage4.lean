import IndexTheory.Index.SpinorZeroOrderH1Bound4
import IndexTheory.Index.FirstJetLift
import IndexTheory.Index.FirstOrderSmoothCommutator
import IndexTheory.Index.SupportedMollification
import IndexTheory.Index.SpinorChartCutoffCompatibility4
import IndexTheory.Index.SpinorChartGraphReconstruction4

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.FirstOrderJetEstimate
open MeasureTheory Filter Set
open FirstOrderGraphMollification FirstOrderSmoothCommutator
open scoped ContDiff Topology
variable {n : ℕ} {V W ι : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Smooth coefficients and an actual smooth input produce an actual smooth
first-order expression, with no weak-derivative hypothesis. -/
theorem contDiff_firstOrder (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) {u : E → V} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hb : ContDiff ℝ ∞ b) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (firstOrder a b v u) := by
  apply ContDiff.add
  · apply ContDiff.sum
    intro j _
    exact (ha j).clm_apply ((hu.contDiff_fderiv_apply (by simp)).comp
      (contDiff_id.prodMk contDiff_const))
  · exact hb.clm_apply hu

/-- A compactly supported smooth function has a genuine compactly supported
first-order image and ordinary Euclidean L2 class. -/
theorem memLp_firstOrder (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) {u : E → V} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hb : ContDiff ℝ ∞ b) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    MemLp (firstOrder a b v u) 2 volume :=
  (contDiff_firstOrder a b v ha hb hu).continuous.memLp_of_hasCompactSupport
    (huc.of_isClosed_subset (isClosed_tsupport _) (SupportedMollification.tsupport_firstOrder_subset a b v u))

/-- The genuine differentiated expression has one L2 estimate chosen before
all smooth compact inputs. This is the classical commutator estimate; no
elliptic estimate or desired operator commutator is assumed. -/
theorem exists_firstJet_image_bound
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E) (w : E)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : E → V), ContDiff ℝ ∞ u → HasCompactSupport u →
      (eLpNorm (firstOrder a b v (fun y => fderiv ℝ u y w)) 2 volume).toReal ≤
        B * ((eLpNorm u 2 volume).toReal +
          (eLpNorm (fun y => fderiv ℝ (firstOrder a b v u) y w) 2 volume).toReal +
          ∑ j, (eLpNorm (fun y => fderiv ℝ u y (v j)) 2 volume).toReal) := by
  classical
  choose C hC using fun j => ((hac j).fderiv_apply ℝ w).exists_bound_of_continuous
    (((ha j).continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨C₀,hC₀⟩ := (hbc.fderiv_apply ℝ w).exists_bound_of_continuous
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
  let B := 1 + (∑ j, max (C j) 0) + max C₀ 0
  have hB1 : 1 ≤ B := by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => le_max_right (C j) 0)
    dsimp only [B]
    linarith [le_max_right C₀ 0]
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hBa (j : ι) (x : E) : ‖fderiv ℝ (a j) x w‖ ≤ B := by
    have hs := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => le_max_right (C k) 0)
      (Finset.mem_univ j)
    have hj := (hC j x).trans (le_max_left (C j) 0)
    dsimp only [B]
    linarith [le_max_right C₀ 0]
  have hBb (x : E) : ‖fderiv ℝ b x w‖ ≤ B := by
    have hs := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => le_max_right (C j) 0)
    have hj := (hC₀ x).trans (le_max_left C₀ 0)
    dsimp only [B]
    linarith
  refine ⟨B,hB,?_⟩
  intro u hu huc
  have hdu (z : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ u x z) :=
    (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hm := memLp_firstOrder a b v ha hb (hdu w) (huc.fderiv_apply ℝ w)
  have hum : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport huc
  have hdm (j : ι) : MemLp (fun x => fderiv ℝ u x (v j)) 2 volume :=
    (hdu (v j)).continuous.memLp_of_hasCompactSupport (huc.fderiv_apply ℝ (v j))
  have hP := contDiff_firstOrder a b v ha hb hu
  have hPc : HasCompactSupport (firstOrder a b v u) :=
    huc.of_isClosed_subset (isClosed_tsupport _) (SupportedMollification.tsupport_firstOrder_subset a b v u)
  have hPm : MemLp (fun x => fderiv ℝ (firstOrder a b v u) x w) 2 volume :=
    ((hP.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hPc.fderiv_apply ℝ w)
  let f : Option ι → E → ℝ := fun i => match i with
    | none => fun x => ‖fderiv ℝ (firstOrder a b v u) x w‖
    | some j => fun x => ‖fderiv ℝ u x (v j)‖
  have hfm (i : Option ι) : MemLp (f i) 2 volume := by
    cases i with
    | none => exact hPm.norm
    | some j => exact (hdm j).norm
  have hp (x : E) : ‖firstOrder a b v (fun y => fderiv ℝ u y w) x‖ ≤
      B * (‖‖u x‖‖ + ∑ i : Option ι, ‖f i x‖) := by
    rw [firstOrder_derivative a b v (fun j => (ha j).differentiable (by simp) x)
      (hb.differentiable (by simp) x) hu.contDiffAt w]
    simp only [f,Fintype.sum_option,norm_norm]
    have he := (norm_sub_le (fderiv ℝ (firstOrder a b v u) x w -
      ∑ j, (fderiv ℝ (a j) x w) (fderiv ℝ u x (v j)))
      ((fderiv ℝ b x w) (u x))).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    have hsum := (norm_sum_le (s := Finset.univ)
      (fun j => (fderiv ℝ (a j) x w) (fderiv ℝ u x (v j)))).trans
      (Finset.sum_le_sum fun j _ => ((fderiv ℝ (a j) x w).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hBa j x) (norm_nonneg _)))
    have hbnd := ((fderiv ℝ b x w).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (hBb x) (norm_nonneg _))
    have hmain := mul_le_mul_of_nonneg_right hB1 (norm_nonneg (fderiv ℝ (firstOrder a b v u) x w))
    rw [← Finset.mul_sum] at hsum
    nlinarith
  have h := Spin4.DiracChartEstimate4.toReal_eLpNorm_le_of_norm_le_add_sum
    hB hm.aestronglyMeasurable hum.norm hfm hp
  simp only [f,Fintype.sum_option] at h
  rw [eLpNorm_norm _ hum.aestronglyMeasurable,eLpNorm_norm _ hPm.aestronglyMeasurable] at h
  simp_rw [eLpNorm_norm _ (hdm _).aestronglyMeasurable] at h
  simpa only [add_assoc] using h
end IndexTheory.Index.FirstOrderJetEstimate

namespace IndexTheory.Index.CutoffChartLift

open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH2 Spin4.WeakChartTranspose4
open HermitianScalarMultiplier ChartTestReconstruction LocalizedReconstruction
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


omit [SecondCountableTopology F] [UnitaryAtlas F V] in
/-- Recover an actual cutoff of an original smooth section by the genuine
compact chart-test construction. All support certificates are produced. -/
theorem exists_cutoff_liftTest (g : SmoothRiemannianMetric I M) (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    let ψ : E → F := chartCoordinatesLinear I a b χ (toSection I _ s) ∘ toEuclidean
    ∃ hs : ContDiff ℝ ∞ ψ, ∃ hc : HasCompactSupport ψ,
      ∃ ht : tsupport ψ ⊆ (extChartAt I a).target,
      ∃ hbs : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet,
        (extChartAt I a).symm '' tsupport ψ ⊆ tsupport χ ∧
        liftTest I g a b ψ hs hc ht hbs = smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s := by
  let ψ : E → F := chartCoordinatesLinear I a b χ (toSection I _ s) ∘ toEuclidean
  have hs : ContDiff ℝ ∞ ψ := (chartCoordinates_contDiff I a b hχ ha hb (toSection I _ s)).comp toEuclidean.contDiff
  have hsupport : tsupport ψ ⊆ (extChartAt I a) '' tsupport χ := by
    have hpre : tsupport ψ ⊆ toEuclidean ⁻¹' tsupport
        (chartCoordinatesLinear I a b χ (toSection I _ s)) := by
      apply closure_minimal
      · intro z hz
        exact subset_tsupport _ hz
      · exact (isClosed_tsupport _).preimage toEuclidean.continuous
    intro z hz
    obtain ⟨x,hx,hxz⟩ := pushed_tsupport_subset I a (isClosed_tsupport χ).isCompact ha
      (cutoffCoordinates_tsupport I b χ (toSection I _ s)) (hpre hz)
    exact ⟨x,hx,toEuclidean.injective hxz⟩
  have himg := image_extChartAt_compact_subset_target_of_subset (I := I) (isClosed_tsupport χ).isCompact ha
  have hc : HasCompactSupport ψ := himg.1.of_isClosed_subset (isClosed_tsupport _) hsupport
  have ht := hsupport.trans himg.2
  have hi : (extChartAt I a).symm '' tsupport ψ ⊆ tsupport χ := by
    rintro x ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hsupport hz
    simpa only [(extChartAt I a).left_inv (by simpa only [extChartAt_source] using ha hy)] using hy
  refine ⟨hs,hc,ht,hi.trans hb,hi,?_⟩
  apply ContMDiffSection.ext
  intro x
  change (trivializationAt F V b).symmL ℝ x (modelTestPullback (I := I) a ψ x) = χ x • toSection I _ s x
  by_cases hx : x ∈ (extChartAt I a).source
  · rw [modelTestPullback_apply a ψ hx]
    change (trivializationAt F V b).symmL ℝ x (pushed I a
      (cutoffCoordinates I b χ (toSection I _ s)) (toEuclidean (extChartAt I a x))) = _
    rw [pushed_apply_of_mem I a _ ⟨_,(extChartAt I a).map_source hx,rfl⟩,
      ContinuousLinearEquiv.symm_apply_apply,(extChartAt I a).left_inv hx]
    change (trivializationAt F V b).symmL ℝ x
      (χ x • (trivializationAt F V b).linearMapAt ℂ x (toSection I _ s x)) = _
    rw [map_smul]
    by_cases hχx : x ∈ tsupport χ
    · congr 1
      have hxb := hb hχx
      rw [(trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hxb]
      change (trivializationAt F V b).symmL ℝ x
        (trivializationAt F V b ⟨x,toSection I _ s x⟩).2 = _
      rw [← (trivializationAt F V b).continuousLinearMapAt_apply_of_mem (R := ℝ) hxb]
      exact (trivializationAt F V b).symmL_continuousLinearMapAt (R := ℝ) hxb _
    · rw [image_eq_zero_of_notMem_tsupport hχx,zero_smul,zero_smul]
  · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (by simpa only [extChartAt_source] using ha h))
    simp only [modelTestPullback,ite_eq_right hx,map_zero,hz,zero_smul]
end IndexTheory.Index.CutoffChartLift

namespace IndexTheory.Index.Spin4.FirstJetImage4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open FirstOrderGraphMollification FirstOrderJetEstimate ChartCoefficients4 ChartCoefficientExtension4
open FirstJetLift CutoffChartLift WeakChartTranspose4 ChartGraphReconstruction4
open HermitianScalarMultiplier WeakDirac4 ChartTestReconstruction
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
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [CompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- For a genuinely supported function, the same compact coefficient extension
preserves the actual chart expression at EVERY point, including outside K. -/
theorem extendedPositiveExpression_eq_chartExpression_supported (a b : M)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (ψ : EuStd → positiveSpinors) (hψ : tsupport ψ ⊆ K) :
    firstOrder (fun j => extendedPositiveCoefficient A g q a b hK hKΩ (some j))
      (extendedPositiveCoefficient A g q a b hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) ψ =
      fun y => positiveChartExpression A g q a b (ψ ∘ toEuclidean) (toEuclidean.symm y) := by
  funext y
  by_cases hy : y ∈ K
  · exact (extendedPositiveExpression_eq_chartExpression_near A g q a b hK hKΩ).self_of_nhdsSet y hy ψ
  · have hys : y ∉ tsupport ψ := fun hh => hy (hψ hh)
    have hz := image_eq_zero_of_notMem_tsupport hys
    have hd := fderiv_of_notMem_tsupport ℝ hys
    simp only [firstOrder,positiveChartExpression,
      ChartCoefficientAlgebra.fderiv_comp_equiv_symm_apply,hd,zero_apply,hz,
      Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,map_zero,add_zero,Finset.sum_const_zero]

omit [T2Space M] [CompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- For a genuinely supported function, the same compact coefficient extension
preserves the actual chart expression at EVERY point, including outside K. -/
theorem extendedNegativeExpression_eq_chartExpression_supported (a b : M)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (ψ : EuStd → negativeSpinors) (hψ : tsupport ψ ⊆ K) :
    firstOrder (fun j => extendedNegativeCoefficient A g q a b hK hKΩ (some j))
      (extendedNegativeCoefficient A g q a b hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) ψ =
      fun y => negativeChartExpression A g q a b (ψ ∘ toEuclidean) (toEuclidean.symm y) := by
  funext y
  by_cases hy : y ∈ K
  · exact (extendedNegativeExpression_eq_chartExpression_near A g q a b hK hKΩ).self_of_nhdsSet y hy ψ
  · have hys : y ∉ tsupport ψ := fun hh => hy (hψ hh)
    have hz := image_eq_zero_of_notMem_tsupport hys
    have hd := fderiv_of_notMem_tsupport ℝ hys
    simp only [firstOrder,negativeChartExpression,
      ChartCoefficientAlgebra.fderiv_comp_equiv_symm_apply,hd,zero_apply,hz,
      Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,map_zero,add_zero,Finset.sum_const_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The literal chart coordinates of D applied to the original first-jet lift
are the genuine compactly extended first-order expression of that derivative. -/
theorem positive_firstJet_extended_coordinates (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    {K : Set EuStd} (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (hχK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ ⊆ K)
    (η : M → ℝ) (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : PositiveSmoothL2 C g) (v : EuStd) :
    chartCoordinatesLinear I a b η (toSection I _
      (positiveTestOperator A g q hm R (firstJetLift I g a b hχ ha hb s v))) =
      firstOrder (fun j => extendedPositiveCoefficient A g q a b hK hKΩ (some j))
        (extendedPositiveCoefficient A g q a b hK hKΩ none) (fun j => EuclideanSpace.single j 1)
        (fun y => fderiv ℝ (chartCoordinatesLinear I a b χ (toSection I _ s)) y v) := by
  have hi := firstJetModel_inverse_support I a b ha (toSection I _ s) v
  have hh := positiveChartTest_output_coordinates A g q hm R a b
    (firstJetModel I a b χ (toSection I _ s) v)
    (firstJetModel_contDiff I a b hχ ha hb (toSection I _ s) v)
    (firstJetModel_hasCompactSupport I a b ha (toSection I _ s) v)
    (firstJetModel_target I a b ha (toSection I _ s) v) (hi.trans hb) η
    (fun x hx => he x (hi hx))
  change chartCoordinatesLinear I a b η (toSection I _
    (positiveTestOperator A g q hm R (firstJetLift I g a b hχ ha hb s v))) = _ at hh
  rw [hh]
  have hsu := (tsupport_fderiv_apply_subset ℝ v).trans
    ((pushed_tsupport_subset I a (isClosed_tsupport χ).isCompact ha
      (cutoffCoordinates_tsupport I b χ (toSection I _ s))).trans hχK)
  exact (extendedPositiveExpression_eq_chartExpression_supported A g q a b hK hKΩ
    (fun y => fderiv ℝ (chartCoordinatesLinear I a b χ (toSection I _ s)) y v) hsu).symm

set_option backward.isDefEq.respectTransparency false in
/-- The literal chart coordinates of D applied to the original first-jet lift
are the genuine compactly extended first-order expression of that derivative. -/
theorem negative_firstJet_extended_coordinates (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    {K : Set EuStd} (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (hχK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ ⊆ K)
    (η : M → ℝ) (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : NegativeSmoothL2 C g) (v : EuStd) :
    chartCoordinatesLinear I a b η (toSection I _
      (negativeTestOperator A g q hm R (firstJetLift I g a b hχ ha hb s v))) =
      firstOrder (fun j => extendedNegativeCoefficient A g q a b hK hKΩ (some j))
        (extendedNegativeCoefficient A g q a b hK hKΩ none) (fun j => EuclideanSpace.single j 1)
        (fun y => fderiv ℝ (chartCoordinatesLinear I a b χ (toSection I _ s)) y v) := by
  have hi := firstJetModel_inverse_support I a b ha (toSection I _ s) v
  have hh := negativeChartTest_output_coordinates A g q hm R a b
    (firstJetModel I a b χ (toSection I _ s) v)
    (firstJetModel_contDiff I a b hχ ha hb (toSection I _ s) v)
    (firstJetModel_hasCompactSupport I a b ha (toSection I _ s) v)
    (firstJetModel_target I a b ha (toSection I _ s) v) (hi.trans hb) η
    (fun x hx => he x (hi hx))
  change chartCoordinatesLinear I a b η (toSection I _
    (negativeTestOperator A g q hm R (firstJetLift I g a b hχ ha hb s v))) = _ at hh
  rw [hh]
  have hsu := (tsupport_fderiv_apply_subset ℝ v).trans
    ((pushed_tsupport_subset I a (isClosed_tsupport χ).isCompact ha
      (cutoffCoordinates_tsupport I b χ (toSection I _ s))).trans hχK)
  exact (extendedNegativeExpression_eq_chartExpression_supported A g q a b hK hKΩ
    (fun y => fderiv ℝ (chartCoordinatesLinear I a b χ (toSection I _ s)) y v) hsu).symm

set_option backward.isDefEq.respectTransparency false in
/-- The same extended operator on the actual cutoff coordinates is exactly
the coordinates of D(χs), including its original Clifford cutoff term. -/
theorem positive_cutoff_extended_coordinates (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    {K : Set EuStd} (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (hχK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ ⊆ K)
    (η : M → ℝ) (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : PositiveSmoothL2 C g) :
    chartCoordinatesLinear I a b η (toSection I _
      (positiveTestOperator A g q hm R (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s))) =
      firstOrder (fun j => extendedPositiveCoefficient A g q a b hK hKΩ (some j))
        (extendedPositiveCoefficient A g q a b hK hKΩ none) (fun j => EuclideanSpace.single j 1)
        (chartCoordinatesLinear I a b χ (toSection I _ s)) := by
  obtain ⟨hs,hc,ht,hbs,hi,hz⟩ := exists_cutoff_liftTest I g a b hχ ha hb s
  have hh := positiveChartTest_output_coordinates A g q hm R a b
    (chartCoordinatesLinear I a b χ (toSection I _ s) ∘ toEuclidean)
    hs hc ht hbs η (fun x hx => he x (hi hx))
  have htest : positiveChartTest g a b
      (chartCoordinatesLinear I a b χ (toSection I _ s) ∘ toEuclidean) hs hc ht hbs =
      smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s := hz
  rw [htest] at hh
  rw [hh]
  have hsu := (pushed_tsupport_subset I a (isClosed_tsupport χ).isCompact ha
    (cutoffCoordinates_tsupport I b χ (toSection I _ s))).trans hχK
  exact (extendedPositiveExpression_eq_chartExpression_supported A g q a b hK hKΩ
    (chartCoordinatesLinear I a b χ (toSection I _ s)) hsu).symm

set_option backward.isDefEq.respectTransparency false in
/-- The same extended operator on the actual cutoff coordinates is exactly
the coordinates of D(χs), including its original Clifford cutoff term. -/
theorem negative_cutoff_extended_coordinates (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    {K : Set EuStd} (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (hχK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ ⊆ K)
    (η : M → ℝ) (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : NegativeSmoothL2 C g) :
    chartCoordinatesLinear I a b η (toSection I _
      (negativeTestOperator A g q hm R (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s))) =
      firstOrder (fun j => extendedNegativeCoefficient A g q a b hK hKΩ (some j))
        (extendedNegativeCoefficient A g q a b hK hKΩ none) (fun j => EuclideanSpace.single j 1)
        (chartCoordinatesLinear I a b χ (toSection I _ s)) := by
  obtain ⟨hs,hc,ht,hbs,hi,hz⟩ := exists_cutoff_liftTest I g a b hχ ha hb s
  have hh := negativeChartTest_output_coordinates A g q hm R a b
    (chartCoordinatesLinear I a b χ (toSection I _ s) ∘ toEuclidean)
    hs hc ht hbs η (fun x hx => he x (hi hx))
  have htest : negativeChartTest g a b
      (chartCoordinatesLinear I a b χ (toSection I _ s) ∘ toEuclidean) hs hc ht hbs =
      smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s := hz
  rw [htest] at hh
  rw [hh]
  have hsu := (pushed_tsupport_subset I a (isClosed_tsupport χ).isCompact ha
    (cutoffCoordinates_tsupport I b χ (toSection I _ s))).trans hχK
  exact (extendedNegativeExpression_eq_chartExpression_supported A g q a b hK hKΩ
    (chartCoordinatesLinear I a b χ (toSection I _ s)) hsu).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The actual original first-jet lift has a uniform Dirac-image estimate.
Only the original H1 norms of s and D(χs) occur; no desired image estimate
or coefficient bound is supplied. -/
theorem exists_positive_firstJet_Dirac_cutoff_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : PositiveSmoothL2 C g,
      ‖positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)‖ ≤
        L * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖) := by
  classical
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,_⟩ :=
    ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (C := C) c d χ hc hd
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hKd := hKΩ.trans hΩd
  let ae := fun j => extendedPositiveCoefficient A g q c d hK hKd (some j)
  let be := extendedPositiveCoefficient A g q c d hK hKd none
  obtain ⟨B,hB,hbound⟩ := exists_firstJet_image_bound ae be
    (fun j => EuclideanSpace.single j 1) v
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKd (some j)).1)
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKd (some j)).2.1)
    (extendedPositiveCoefficient_properties A g q R c d hK hKd none).1
    (extendedPositiveCoefficient_properties A g q R c d hK hKd none).2.1
  obtain ⟨E,hE,hrec⟩ := LocalizedReconstruction.exists_smoothMultiplier_norm_le_chart
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d hη hηc hηd
  obtain ⟨D,hD,hderiv⟩ := H1ChartDerivatives4.exists_negative_arbitrary_cutoff_derivative_le_oldH1
    A g q R ρ a b ha hb c d ηm hηc hηd v
  choose K hKpos hjets using fun j : Fin (Module.finrank ℝ E4) =>
    H1ChartDerivatives4.exists_positive_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d χ hc hd (EuclideanSpace.single j 1)
  obtain ⟨V,hVp,hVal⟩ := exists_chartCoordinates_norm_le
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
  have hV : 0 ≤ V := hVp.le
  let L := E * B * (V + D + ∑ j, K j)
  refine ⟨L,mul_nonneg (mul_nonneg hE.le hB)
    (add_nonneg (add_nonneg hV hD) (Finset.sum_nonneg fun j _ => hKpos j)),?_⟩
  intro s
  let u := chartCoordinatesLinear I c d χ (toSection I _ s)
  let t := positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)
  let dχs := positiveTestOperator A g q hm R
    (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  have htfix : smoothMultiplier I (riemannianVolumeMeasure I M g) hη t = t := by
    apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
    rw [← multiplierL2_smooth]
    exact positiveChartTest_output_fixed A g q hm R c d
      (firstJetModel I c d χ (toSection I _ s) v)
      (firstJetModel_contDiff I c d χ.contMDiff hc hd (toSection I _ s) v)
      (firstJetModel_hasCompactSupport I c d hc (toSection I _ s) v)
      (firstJetModel_target I c d hc (toSection I _ s) v)
      ((firstJetModel_inverse_support I c d hc (toSection I _ s) v).trans hd) hη
      (fun x hx => he x (firstJetModel_inverse_support I c d hc (toSection I _ s) v hx))
  have hrec' := hrec t
  rw [htfix] at hrec'
  have hcoord := positive_firstJet_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s v
  have hchart : ‖smoothChartL2 I g c d hη hηc hηd t‖ =
      (eLpNorm (firstOrder ae be (fun j => EuclideanSpace.single j 1)
        (fun y => fderiv ℝ u y v)) 2 volume).toReal := by
    simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
  rw [hchart] at hrec'
  have heuc := hbound u (chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s))
    (chartCoordinates_hasCompactSupport I c d hc (toSection I _ s))
  have hnorm := ConnectionH1ReverseComparison4.positive_norm_le_H1 g ρ a b ha hb s
  have hval := (hVal s).trans (mul_le_mul_of_nonneg_left hnorm hV)
  change ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ ≤
    V * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ at hval
  simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hval
  have hj (j : Fin (Module.finrank ℝ E4)) := hjets j s
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hj
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
  rw [← Finset.sum_mul] at hsum
  have hder := hderiv dχs
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hder
  have hzero := positive_cutoff_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s
  change (eLpNorm (fun y => fderiv ℝ (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) 2 volume).toReal ≤ _ at hder
  rw [hzero] at hder
  have hnum := add_le_add (add_le_add hval hder) hsum
  have hnonnegN := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s)
  have hnonnegM := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb dχs)
  have hsumK : 0 ≤ ∑ j, K j := Finset.sum_nonneg fun j _ => hKpos j
  have halgebra : V * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
      D * ‖smoothEmbeddingH1 I g ρ a b ha hb dχs‖ +
      (∑ j, K j) * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
      (V + D + ∑ j, K j) * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
        ‖smoothEmbeddingH1 I g ρ a b ha hb dχs‖) := by
    nlinarith [mul_nonneg hV hnonnegM,mul_nonneg hD hnonnegN,mul_nonneg hsumK hnonnegM]
  exact hrec'.trans ((mul_le_mul_of_nonneg_left
    (heuc.trans (mul_le_mul_of_nonneg_left (hnum.trans halgebra) hB)) hE.le).trans_eq (by dsimp only [L]; ring))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The actual original first-jet lift has a uniform Dirac-image estimate.
Only the original H1 norms of s and D(χs) occur; no desired image estimate
or coefficient bound is supplied. -/
theorem exists_negative_firstJet_Dirac_cutoff_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : NegativeSmoothL2 C g,
      ‖negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)‖ ≤
        L * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖) := by
  classical
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,_⟩ :=
    ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (C := C) c d χ hc hd
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hKd := hKΩ.trans hΩd
  let ae := fun j => extendedNegativeCoefficient A g q c d hK hKd (some j)
  let be := extendedNegativeCoefficient A g q c d hK hKd none
  obtain ⟨B,hB,hbound⟩ := exists_firstJet_image_bound ae be
    (fun j => EuclideanSpace.single j 1) v
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKd (some j)).1)
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKd (some j)).2.1)
    (extendedNegativeCoefficient_properties A g q R c d hK hKd none).1
    (extendedNegativeCoefficient_properties A g q R c d hK hKd none).2.1
  obtain ⟨E,hE,hrec⟩ := LocalizedReconstruction.exists_smoothMultiplier_norm_le_chart
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d hη hηc hηd
  obtain ⟨D,hD,hderiv⟩ := H1ChartDerivatives4.exists_positive_arbitrary_cutoff_derivative_le_oldH1
    A g q R ρ a b ha hb c d ηm hηc hηd v
  choose K hKpos hjets using fun j : Fin (Module.finrank ℝ E4) =>
    H1ChartDerivatives4.exists_negative_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d χ hc hd (EuclideanSpace.single j 1)
  obtain ⟨V,hVp,hVal⟩ := exists_chartCoordinates_norm_le
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
  have hV : 0 ≤ V := hVp.le
  let L := E * B * (V + D + ∑ j, K j)
  refine ⟨L,mul_nonneg (mul_nonneg hE.le hB)
    (add_nonneg (add_nonneg hV hD) (Finset.sum_nonneg fun j _ => hKpos j)),?_⟩
  intro s
  let u := chartCoordinatesLinear I c d χ (toSection I _ s)
  let t := negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)
  let dχs := negativeTestOperator A g q hm R
    (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  have htfix : smoothMultiplier I (riemannianVolumeMeasure I M g) hη t = t := by
    apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
    rw [← multiplierL2_smooth]
    exact negativeChartTest_output_fixed A g q hm R c d
      (firstJetModel I c d χ (toSection I _ s) v)
      (firstJetModel_contDiff I c d χ.contMDiff hc hd (toSection I _ s) v)
      (firstJetModel_hasCompactSupport I c d hc (toSection I _ s) v)
      (firstJetModel_target I c d hc (toSection I _ s) v)
      ((firstJetModel_inverse_support I c d hc (toSection I _ s) v).trans hd) hη
      (fun x hx => he x (firstJetModel_inverse_support I c d hc (toSection I _ s) v hx))
  have hrec' := hrec t
  rw [htfix] at hrec'
  have hcoord := negative_firstJet_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s v
  have hchart : ‖smoothChartL2 I g c d hη hηc hηd t‖ =
      (eLpNorm (firstOrder ae be (fun j => EuclideanSpace.single j 1)
        (fun y => fderiv ℝ u y v)) 2 volume).toReal := by
    simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
  rw [hchart] at hrec'
  have heuc := hbound u (chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s))
    (chartCoordinates_hasCompactSupport I c d hc (toSection I _ s))
  have hnorm := ConnectionH1ReverseComparison4.negative_norm_le_H1 g ρ a b ha hb s
  have hval := (hVal s).trans (mul_le_mul_of_nonneg_left hnorm hV)
  change ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ ≤
    V * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ at hval
  simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hval
  have hj (j : Fin (Module.finrank ℝ E4)) := hjets j s
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hj
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
  rw [← Finset.sum_mul] at hsum
  have hder := hderiv dχs
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hder
  have hzero := negative_cutoff_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s
  change (eLpNorm (fun y => fderiv ℝ (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) 2 volume).toReal ≤ _ at hder
  rw [hzero] at hder
  have hnum := add_le_add (add_le_add hval hder) hsum
  have hnonnegN := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s)
  have hnonnegM := norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb dχs)
  have hsumK : 0 ≤ ∑ j, K j := Finset.sum_nonneg fun j _ => hKpos j
  have halgebra : V * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
      D * ‖smoothEmbeddingH1 I g ρ a b ha hb dχs‖ +
      (∑ j, K j) * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
      (V + D + ∑ j, K j) * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
        ‖smoothEmbeddingH1 I g ρ a b ha hb dχs‖) := by
    nlinarith [mul_nonneg hV hnonnegM,mul_nonneg hD hnonnegN,mul_nonneg hsumK hnonnegM]
  exact hrec'.trans ((mul_le_mul_of_nonneg_left
    (heuc.trans (mul_le_mul_of_nonneg_left (hnum.trans halgebra) hB)) hE.le).trans_eq (by dsimp only [L]; ring))


open ZeroOrderH1Four WeakLocalization4
variable [SigmaCompactSpace M] [BoundarylessManifold I M]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The actual original first-jet Dirac images are bounded by the old H1
norms of s and D_A s, with ONE geometric constant for both chiralities.
The cutoff product rule and fixed smooth H1 multipliers remove D_A(χs). -/
theorem exists_firstJet_Dirac_bound
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)‖ ≤
          L * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)‖ ≤
          L * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  obtain ⟨Lp,hLp,hp⟩ := exists_positive_firstJet_Dirac_cutoff_bound A g q hm R ρ a b ha hb c d χ hc hd v
  obtain ⟨Ln,hLn,hn⟩ := exists_negative_firstJet_Dirac_cutoff_bound A g q hm R ρ a b ha hb c d χ hc hd v
  obtain ⟨Km,hKm,hmp,hmn⟩ := exists_uniform_smoothMultiplier_oldH1_bound g q hm hq ρ a b ha hb χ.contMDiff
  obtain ⟨Kc,hKc,hcp,hcn⟩ := exists_uniform_cutoffSymbolSmooth_oldH1_bound g q hm hq ρ a b ha hb χ.contMDiff
  have hB : 0 ≤ 1 + Km + Kc := by positivity
  refine ⟨(Lp + Ln) * (1 + Km + Kc),mul_nonneg (add_nonneg hLp hLn) hB,?_,?_⟩
  · intro s
    have hcut : ‖smoothEmbeddingH1 I g ρ a b ha hb
        (positiveTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        Km * ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ +
          Kc * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
      rw [positiveTestOperator_cutoff g q hm hq χ.contMDiff A R,map_add]
      exact (norm_add_le _ _).trans (add_le_add (hmn _) (hcp s))
    have hnum : ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
        ‖smoothEmbeddingH1 I g ρ a b ha hb
          (positiveTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        (1 + Km + Kc) * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖) := by
      nlinarith [norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s),
        norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)),
        mul_nonneg hKm (norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s)),
        mul_nonneg hKc (norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)))]
    calc
      _ ≤ Lp * ((1 + Km + Kc) * _) := (hp s).trans (mul_le_mul_of_nonneg_left hnum hLp)
      _ ≤ (Lp + Ln) * ((1 + Km + Kc) * _) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hLn) (mul_nonneg hB (by positivity))
      _ = _ := (mul_assoc _ _ _).symm
  · intro s
    have hcut : ‖smoothEmbeddingH1 I g ρ a b ha hb
        (negativeTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        Km * ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ +
          Kc * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
      rw [negativeTestOperator_cutoff g q hm hq χ.contMDiff A R,map_add]
      exact (norm_add_le _ _).trans (add_le_add (hmp _) (hcn s))
    have hnum : ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
        ‖smoothEmbeddingH1 I g ρ a b ha hb
          (negativeTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        (1 + Km + Kc) * (‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖) := by
      nlinarith [norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s),
        norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)),
        mul_nonneg hKm (norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s)),
        mul_nonneg hKc (norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)))]
    calc
      _ ≤ Ln * ((1 + Km + Kc) * _) := (hn s).trans (mul_le_mul_of_nonneg_left hnum hLn)
      _ ≤ (Lp + Ln) * ((1 + Km + Kc) * _) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hLp) (mul_nonneg hB (by positivity))
      _ = _ := (mul_assoc _ _ _).symm

end IndexTheory.Index.Spin4.FirstJetImage4

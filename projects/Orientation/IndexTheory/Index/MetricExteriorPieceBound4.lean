import IndexTheory.Index.MetricExteriorOutput4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricExteriorPieceBound4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open Spin4 Spin4.ChartCoefficients4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 SmoothDPlus4 MetricExteriorOutput4 ExteriorFrameWordBound
open MetricExteriorLocalFormula4 ExteriorCoordinateBound
open MetricCotangentFiniteWordBounds HermitianSectionChartL2
open FiniteWordEmbeddings OrderedWordNorm
open scoped Manifold ContDiff Topology

private theorem finite_frame_reg {d : ℕ} {T : Type*} [Fintype T]
    (θ : T → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ))
    (u : T → EuclideanSpace ℝ (Fin d) → ℝ)
    (hθ : ∀ t, ContDiff ℝ ∞ (θ t)) (hu : ∀ t, ContDiff ℝ ∞ (u t))
    (hc : ∀ t, HasCompactSupport (u t)) :
    ContDiff ℝ ∞ (extDeriv (fun x => ∑ t, u t x • θ t x)) ∧
      HasCompactSupport (extDeriv (fun x => ∑ t, u t x • θ t x)) := by
  have hs : ContDiff ℝ ∞ (fun x => ∑ t, u t x • θ t x) :=
    ContDiff.sum (fun t _ => (hu t).smul (hθ t))
  have hsc : HasCompactSupport (fun x => ∑ t, u t x • θ t x) := by
    have hsum := HasCompactSupport.finset_sum (s := Finset.univ)
      (f := fun t x => u t x • θ t x) (fun t _ => (hc t).smul_right)
    have he : (∑ t, fun x => u t x • θ t x) = (fun x => ∑ t, u t x • θ t x) := by
      funext x
      exact Finset.sum_apply x Finset.univ _
    exact he ▸ hsum
  exact ⟨(ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ).contDiff.comp
      (hs.fderiv_right (by simp)),
    (hsc.fderiv ℝ).comp_left (map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ))⟩

private theorem finite_frame_tsupport {d : ℕ} {T : Type*} [Fintype T]
    (θ : T → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ))
    (u : T → EuclideanSpace ℝ (Fin d) → ℝ) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) (hu : ∀ t, tsupport (u t) ⊆ K) :
    tsupport (extDeriv (fun x => ∑ t, u t x • θ t x)) ⊆ K := by
  have hs : tsupport (fun x => ∑ t, u t x • θ t x) ⊆ K := by
    apply closure_minimal _ hK
    intro x hx
    by_contra hn
    have he t : u t x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hu t h))
    exact hx (by simp only [he,zero_smul,Finset.sum_const_zero])
  exact (tsupport_comp_subset (map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ)) _).trans
    ((tsupport_fderiv_subset ℝ).trans hs)

local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem euclideanOneForm_scalar (c : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (y : EuStd) :
    euclideanOneForm c (ρ • α) y =
      ρ (chartInverse (I := I) c y) • euclideanOneForm c α y := by
  ext v
  simp only [euclideanOneForm,coordinateOneForm,continuousAlternatingMap_trivializationAt_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,DifferentialForm.ofCotangent_apply,
    ContinuousAlternatingMap.smul_apply]
  rfl

omit [BoundarylessManifold I M] in
private theorem cutoff_exterior_zero (c : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M)
    (hx : x ∈ (extChartAt I c).source) (hn : x ∉ tsupport (ρ : M → ℝ)) :
    extDeriv (euclideanOneForm c (ρ • α)) (toEuclidean ((extChartAt I c) x)) = 0 := by
  have hi : chartInverse (I := I) c (toEuclidean ((extChartAt I c) x)) = x := by
    dsimp only [chartInverse]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I c).left_inv hx
  have hc : ContinuousAt (chartInverse (I := I) c) (toEuclidean ((extChartAt I c) x)) := by
    have h := (continuousOn_extChartAt_symm (I := I) c).continuousAt
      ((isOpen_extChartAt_target c).mem_nhds ((extChartAt I c).map_source hx))
    have h' : ContinuousAt (extChartAt I c).symm
        (toEuclidean.symm (toEuclidean ((extChartAt I c) x))) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
    exact h'.comp toEuclidean.symm.continuousAt
  have hz : ∀ᶠ y in 𝓝 (toEuclidean ((extChartAt I c) x)),
      ρ (chartInverse (I := I) c y) = 0 := by
    have h := notMem_tsupport_iff_eventuallyEq.mp hn
    have ht : Tendsto (chartInverse (I := I) c)
        (𝓝 (toEuclidean ((extChartAt I c) x))) (𝓝 x) := by simpa only [hi] using hc.tendsto
    exact ht.eventually h
  have he : euclideanOneForm c (ρ • α) =ᶠ[𝓝 (toEuclidean ((extChartAt I c) x))] 0 := by
    filter_upwards [hz] with y hy
    rw [euclideanOneForm_scalar c ρ α y,hy,zero_smul]
    rfl
  rw [he.extDeriv_eq]
  unfold extDeriv
  rw [fderiv_zero]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ)


variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {ι κ : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Genuine local piece estimate: all words through three of the actual
metric C6 cutoff exterior are bounded by the original real-cotangent H4 norm.
Both cutoffs and all independent frames are fixed before the variable form. -/
theorem exists_cutoff_piece_word_bound (c bQ bC : M) (ρ χ : C^∞⟮I,M;ℝ⟯)
    (hρc : tsupport (ρ : M → ℝ) ⊆ (chartAt H c).source)
    (hρQ : tsupport (ρ : M → ℝ) ⊆ (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber bQ).baseSet)
    (hρC : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt bC))
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχC : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt bC)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      WordL2Bound 3 (chartCoordinatesLinear (F := C6) (V := (complexCore C).Fiber) I c bC χ
        (fromComplexForm C g q hm hq (imaginaryExterior (ρ • α))))
        (K * originalSmoothH4Size Q σ a₀ b₀ ha₀ hb₀ (Q.fromRealForm α)) := by
  classical
  obtain ⟨θ,hθ,hθc,A,hA,hF⟩ := exists_actual_supported_exterior_bound Q σ a₀ b₀ ha₀ hb₀ c bQ ρ hρc hρQ
  let K : Set EuStd := (fun x => toEuclidean ((extChartAt I c) x)) '' tsupport (ρ : M → ℝ)
  have hK : IsCompact K := by
    have h := (image_extChartAt_compact_subset_target_of_subset (I := I)
      (isClosed_tsupport (ρ : M → ℝ)).isCompact hρc).1
    simpa only [K,Set.image_image] using h.image toEuclidean.continuous
  have hKΩ : K ⊆ chartCoefficientDomain (C := C) c bC := by
    rintro y ⟨x,hx,rfl⟩
    apply (mem_chartCoefficientDomain (C := C) c bC _).mpr
    have hxs : x ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hρc hx
    constructor
    · simpa only [ContinuousLinearEquiv.symm_apply_apply] using (extChartAt I c).map_source hxs
    · have hi : chartInverse (I := I) c (toEuclidean ((extChartAt I c) x)) = x := by
        dsimp only [chartInverse]
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact (extChartAt I c).left_inv hxs
      rw [hi]
      exact hρC hx
  obtain ⟨T,hT,hTc,hTe,L,hL,hboundT⟩ := exists_compact_outputField_word_bound C g q hq c bC hK hKΩ
  let B : EuStd → C6 →L[ℝ] C6 := fun y => pushed I c (χ : M → ℝ) y • ContinuousLinearMap.id ℝ C6
  have hχs : ContDiff ℝ ∞ (pushed I c (χ : M → ℝ)) :=
    contDiff_pushed I c (isClosed_tsupport (χ : M → ℝ)).isCompact hχc subset_rfl χ.contMDiff
  have hχcompact : HasCompactSupport (pushed I c (χ : M → ℝ)) :=
    pushed_hasCompactSupport I c (isClosed_tsupport (χ : M → ℝ)).isCompact hχc subset_rfl
  have hB : ContDiff ℝ ∞ B := hχs.smul contDiff_const
  have hBc : HasCompactSupport B := hχcompact.smul_right (f' := fun _ : EuStd => ContinuousLinearMap.id ℝ C6)
  obtain ⟨D,hD,hboundB⟩ := exists_uniform_fixed_third_word_bound B hB hBc
  refine ⟨D*L*A,mul_nonneg (mul_nonneg hD hL) hA,?_⟩
  intro α
  let u (r : Fin 4) := pushed I c (scalarComponent Q bQ ρ α r)
  let F := extDeriv (fun y => ∑ r : Fin 4, u r y • θ r y)
  let w := fun y => T y (F y)
  have hu r : ContDiff ℝ ∞ (u r) := by
    dsimp only [u]
    rw [scalarComponent_pushed Q c bQ ρ α r]
    exact (realComponent r).contDiff.comp
      (chartCoordinates_contDiff I c bQ ρ.contMDiff hρc hρQ (Q.fromRealForm α))
  have huc r : HasCompactSupport (u r) := by
    dsimp only [u]
    rw [scalarComponent_pushed Q c bQ ρ α r]
    exact (chartCoordinates_hasCompactSupport I c bQ hρc (Q.fromRealForm α)).comp_left
      (map_zero (realComponent r))
  have hus r : tsupport (u r) ⊆ K := by
    have hs : tsupport (scalarComponent Q bQ ρ α r) ⊆ tsupport (ρ : M → ℝ) :=
      (tsupport_comp_subset (map_zero (realComponent r)) _).trans
        (cutoffCoordinates_tsupport I bQ ρ (Q.fromRealForm α))
    exact pushed_tsupport_subset I c (isClosed_tsupport (ρ : M → ℝ)).isCompact hρc hs
  have hFreg := finite_frame_reg θ u hθ hu huc
  have hFs : tsupport F ⊆ K := finite_frame_tsupport θ u hK.isClosed hus
  have hws : tsupport w ⊆ K := (closure_mono (by
    intro y hy
    change F y ≠ 0
    intro hz
    exact hy (by change T y (F y) = 0; rw [hz,map_zero]))).trans hFs
  have hw : ContDiff ℝ ∞ w := hT.clm_apply hFreg.1
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport _) hws
  have hα := hF α
  have hN : 0 ≤ A * originalSmoothH4Size Q σ a₀ b₀ ha₀ hb₀ (Q.fromRealForm α) :=
    ENNReal.toReal_nonneg.trans (hα.2.1 0 (by omega) ![])
  have hwb := hboundT F hFreg.1 hFreg.2 _ hN hα.2.1
  have hlast := hboundB w hw hwc _ (mul_nonneg hL hN) hwb
  have he : chartCoordinatesLinear (F := C6) (V := (complexCore C).Fiber) I c bC χ
      (fromComplexForm C g q hm hq (imaginaryExterior (ρ • α))) = fun y => B y (w y) := by
    have hl (x : M) (hx : x ∈ (extChartAt I c).source) :
        cutoffCoordinates (F := C6) (V := (complexCore C).Fiber) I bC χ (fromComplexForm C g q hm hq (imaginaryExterior (ρ • α))) x =
          χ x • w (toEuclidean ((extChartAt I c) x)) := by
      by_cases hχx : χ x = 0
      · change χ x • _ = χ x • _
        rw [hχx,zero_smul,zero_smul]
      have hxC := hχC (subset_tsupport (χ : M → ℝ) hχx)
      change χ x • ((trivializationAt C6 (complexCore C).Fiber bC).linearMapAt ℂ x _) = _
      rw [(trivializationAt C6 (complexCore C).Fiber bC).coe_linearMapAt_of_mem (R := ℂ) hxC]
      congr 1
      have hcoord := outputField_original_form C g q hq hm c bC (realExterior (ρ • α)) x hx hxC
      by_cases hρx : x ∈ tsupport (ρ : M → ℝ)
      · have hxK : toEuclidean ((extChartAt I c) x) ∈ K := ⟨x,hρx,rfl⟩
        have ht := hTe.self_of_nhdsSet hxK
        have hh := congrArg (outputField C g q c bC (toEuclidean ((extChartAt I c) x))) (hα.2.2 x hρx)
        exact hcoord.symm.trans (hh.trans (by dsimp only [w]; rw [ht]))
      · have hnK : toEuclidean ((extChartAt I c) x) ∉ K := by
          rintro ⟨z,hz,heq⟩
          have heq' := toEuclidean.injective heq
          have hzsrc : z ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hρc hz
          exact hρx (((extChartAt I c).injOn hzsrc hx heq') ▸ hz)
        have hwzero : w (toEuclidean ((extChartAt I c) x)) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hnK (hws h))
        rw [hwzero]
        have hg := realExterior_euclidean c (ρ • α) x hx
        have hz := cutoff_exterior_zero c ρ α x hx hρx
        exact hcoord.symm.trans ((congrArg (outputField C g q c bC (toEuclidean ((extChartAt I c) x)))
          (hg.trans hz)).trans (map_zero _))
    funext y
    by_cases hy : y ∈ chartTargetEuclid (I := I) c
    · have hz : toEuclidean.symm y ∈ (extChartAt I c).target := by
        obtain ⟨z,hz,rfl⟩ := hy
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
      let x := chartInverse (I := I) c y
      have hx : x ∈ (extChartAt I c).source := (extChartAt I c).map_target hz
      have hxy : toEuclidean ((extChartAt I c) x) = y := by
        dsimp only [x,chartInverse]
        rw [(extChartAt I c).right_inv hz,ContinuousLinearEquiv.apply_symm_apply]
      change pushed I c _ y = pushed I c (χ : M → ℝ) y • w y
      rw [pushed_apply_of_mem I c _ hy,pushed_apply_of_mem I c _ hy]
      exact (hl x hx).trans (congrArg (fun z => χ x • w z) hxy)
    · change pushed I c _ y = pushed I c (χ : M → ℝ) y • w y
      rw [pushed_apply_of_notMem I c _ hy,pushed_apply_of_notMem I c _ hy,zero_smul]
  rw [he]
  exact fun k hk v => (hlast k hk v).trans_eq (by ring)

end IndexTheory.Index.MetricExteriorPieceBound4

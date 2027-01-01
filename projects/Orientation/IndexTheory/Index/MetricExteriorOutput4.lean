import IndexTheory.Index.ExteriorFrameWordBound
import IndexTheory.Index.FixedGeometryWordProducts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricExteriorOutput4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open TwoFormRepresentation4
open Spin4 Spin4.ChartCoefficients4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 SmoothDPlus4 HermitianSectionChartL2
open scoped Manifold ContDiff Topology
section ThirdWords
open OrderedWordNorm FiniteWordEmbeddings FiniteMixedProducts
variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

private theorem eight_jet_bound {u : E → F} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    {N : ℝ} (hb : WordL2Bound 3 u N) (v w t : Fin d) (i : Fin 8) :
    ‖(ThirdMatrixProduct.orderedJets_memLp (μ := (volume : Measure E)) hu hc (e v) (e w) (e t) i).toLp _‖ ≤ N := by
  rw [Lp.norm_toLp]
  fin_cases i
  · exact hb 0 (by omega) ![]
  · exact hb 1 (by omega) ![v]
  · exact hb 1 (by omega) ![w]
  · exact hb 1 (by omega) ![t]
  · exact hb 2 (by omega) ![v,w]
  · exact hb 2 (by omega) ![v,t]
  · exact hb 2 (by omega) ![w,t]
  · exact hb 3 (by omega) ![v,w,t]

private theorem exists_fixed_word_bound3
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (r : ℕ) (hr : r ≤ 3) (α : Fin r → Fin d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E → F), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ N : ℝ, WordL2Bound 3 u N → l2Size (orderedPartial r α (fun x => B x (u x))) ≤ K*N := by
  interval_cases r
  · obtain ⟨K,hK,hbound⟩ := ZeroOrderH1.exists_matrix_firstJet_bound B hB hBc 0
    refine ⟨K,hK,fun u hu hc N hb => ?_⟩
    have h := apply_sup_L2_bound hB.continuous.aestronglyMeasurable
      (memLp_orderedPartial 0 ![] hu hc) hK (fun x => (hbound x).1)
    exact h.2.trans (mul_le_mul_of_nonneg_left (hb 0 (by omega) ![]) hK)
  · obtain ⟨K,hK,hbound⟩ := ZeroOrderH1.exists_matrix_firstJet_bound B hB hBc (e (α 0))
    refine ⟨2*K,mul_nonneg (by norm_num) hK,fun u hu hc N hb => ?_⟩
    have hp := memLp_orderedPartial 1 α (hB.clm_apply hu) (hc.mono (by
      intro x hx
      change B x (u x) ≠ 0 at hx
      change u x ≠ 0
      intro hz
      exact hx (by rw [hz,map_zero])))
    have hh := ZeroOrderH1.derivative_matrix_product_toLp_le (μ := (volume : Measure E)) hB (e (α 0)) hK hbound hu
      (memLp_orderedPartial 0 ![] hu hc) (memLp_orderedPartial 1 ![α 0] hu hc) hp
    simp only [Lp.norm_toLp] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hb 0 (by omega) ![]) (hb 1 (by omega) ![α 0])) hK).trans_eq (by ring))
  · obtain ⟨K,hK,hbound⟩ := SecondMatrixProduct.exists_secondJet_bound B hB hBc (e (α 0)) (e (α 1))
    refine ⟨4*K,mul_nonneg (by norm_num) hK,fun u hu hc N hb => ?_⟩
    have hprod : HasCompactSupport (fun x => B x (u x)) := hc.mono (by
      intro x hx
      change B x (u x) ≠ 0 at hx
      change u x ≠ 0
      intro hz
      exact hx (by rw [hz,map_zero]))
    have hp := memLp_orderedPartial 2 α (hB.clm_apply hu) hprod
    have hh := SecondMatrixProduct.second_product_toLp_le (μ := (volume : Measure E)) hB (e (α 0)) (e (α 1)) hK hbound hu
      (memLp_orderedPartial 0 ![] hu hc) (memLp_orderedPartial 1 ![α 0] hu hc)
      (memLp_orderedPartial 1 ![α 1] hu hc) (memLp_orderedPartial 2 ![α 0,α 1] hu hc) hp
    simp only [Lp.norm_toLp] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (hb 0 (by omega) ![]) (hb 1 (by omega) ![α 0]))
        (hb 1 (by omega) ![α 1])) (hb 2 (by omega) ![α 0,α 1])) hK).trans_eq (by ring))
  · obtain ⟨K,hK,hbound⟩ := ThirdMatrixProduct.exists_uniform_third_product_bound
      (μ := (volume : Measure E)) B hB hBc (e (α 0)) (e (α 1)) (e (α 2))
    refine ⟨8*K,mul_nonneg (by norm_num) hK,fun u hu hc N hb => ?_⟩
    have hh := hbound u hu (ThirdMatrixProduct.orderedJets_memLp (μ := (volume : Measure E)) hu hc _ _ _)
    rw [Lp.norm_toLp] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => eight_jet_bound hu hc hb (α 0) (α 1) (α 2) i) hK).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
/-- One fixed-geometry constant controls all words through three, before both
the input and its individual L2 jet bound. -/
theorem exists_uniform_fixed_third_word_bound
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E → F), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ N : ℝ, 0 ≤ N → WordL2Bound 3 u N → WordL2Bound 3 (fun x => B x (u x)) (K*N) := by
  classical
  let W := Σ r : Fin 4, Fin r.val → Fin d
  have hword (w : W) := exists_fixed_word_bound3 B hB hBc w.1.val (by omega) w.2
  choose K hK hb using hword
  refine ⟨∑ w : W, K w, Finset.sum_nonneg fun w _ => hK w, ?_⟩
  intro u hu hc N hN hinput r hr α
  let w : W := ⟨⟨r,by omega⟩,α⟩
  exact (hb w u hu hc N hinput).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun z _ => hK z) (Finset.mem_univ w)) hN)

end ThirdWords

local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
local notation "U2" => EuStd [⋀^Fin 2]→L[ℝ] ℝ
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

include hq in
private theorem frameDirection_smooth (a b : M) (r : Fin 4) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    ContDiffAt ℝ ∞ (pushedFrameDirection (C := C) g q a b r) y := by
  obtain ⟨hz,hb⟩ := (mem_chartCoefficientDomain (C := C) a b y).mp hy
  have hs : chartInverse (I := I) a y ∈ (chartAt H a).source := by
    simpa only [chartInverse,extChartAt_source] using (extChartAt I a).map_target hz
  have hbase : chartInverse (I := I) a y ∈ (trivializationAt R4 (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hs
  have hframe := (hq (C.indexAt b) (EuclideanSpace.single r 1)).contMDiffAt
    ((C.isOpen_baseSet (C.indexAt b)).mem_nhds hb)
  have hc := (contMDiffAt_section_iff_chartE I a _ hbase).mp hframe
  have hi := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  have hc' : ContDiffAt ℝ ∞
      (frameChartDirection a (fun x => ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1))) (toEuclidean.symm y) := (hc.comp (toEuclidean.symm y) hi).contDiffAt
  exact toEuclidean.contDiff.contDiffAt.comp y (hc'.comp y toEuclidean.symm.contDiff.contDiffAt)

/-- The actual metric tangent frame in the same Euclidean base coordinates. -/
def frameMap (a b : M) (y : EuStd) : R4 →L[ℝ] EuStd :=
  ∑ r : Fin 4, (EuclideanSpace.proj r).smulRight (pushedFrameDirection (C := C) g q a b r y)

omit [I.Boundaryless] in
@[simp] theorem frameMap_single (a b : M) (y : EuStd) (r : Fin 4) :
    frameMap C g q a b y (EuclideanSpace.single r 1) =
      pushedFrameDirection (C := C) g q a b r y := by
  simp [frameMap,ContinuousLinearMap.smulRight_apply]

include hq in
theorem frameMap_contDiffOn (a b : M) :
    ContDiffOn ℝ ∞ (frameMap C g q a b) (chartCoefficientDomain (C := C) a b) := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.sum
  intro r _
  exact contDiffAt_const.smulRight (frameDirection_smooth C g q hq a b r hy)

/-- Genuine coordinate-to-metric-C6 conversion with the physical i factor.
It is real linear; no coordinate norm is identified with the C6 norm. -/
def outputField (a b : M) (y : EuStd) : U2 →L[ℝ] C6 :=
  ((MetricComplexTwoForm4.coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).toContinuousLinearMap.restrictScalars ℝ).comp
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM (frameMap C g q a b y)).comp
      (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ EuStd ℝ ℂ (Fin 2)
        (Complex.I • Complex.ofRealCLM)))

omit [I.Boundaryless] in
theorem outputField_apply (a b : M) (y : EuStd) (θ : U2) (p : Fin 6) :
    outputField C g q a b y θ p = Complex.I *
      (θ ![pushedFrameDirection (C := C) g q a b (pairFirst p) y,
        pushedFrameDirection (C := C) g q a b (pairSecond p) y] : ℂ) := by
  change Complex.I * (θ (frameMap C g q a b y ∘
    ![(EuclideanSpace.basisFun (Fin 4) ℝ) (pairFirst p),
      (EuclideanSpace.basisFun (Fin 4) ℝ) (pairSecond p)]) : ℂ) = _
  congr 2
  congr 1
  funext i
  fin_cases i <;> simp

include hq in
theorem outputField_contDiffOn (a b : M) :
    ContDiffOn ℝ ∞ (outputField C g q a b) (chartCoefficientDomain (C := C) a b) := by
  have hp : ContDiff ℝ ∞ (fun L : R4 →L[ℝ] EuStd =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM L :
        (EuStd [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] (R4 [⋀^Fin 2]→L[ℝ] ℂ))) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_of_space_real
      (F₁ := R4) (F₁' := EuStd) (F₂ := ℂ) (ι := Fin 2)).of_le (by simp)
  exact contDiffOn_const.clm_comp
    ((hp.comp_contDiffOn (frameMap_contDiffOn C g q hq a b)).clm_comp contDiffOn_const)


omit [I.Boundaryless] in
/-- The conversion field agrees with the original metric bundle coordinates
of every genuine smooth real tangent two-form, after physical multiplication
by i. Independent base and spin frames are retained. -/
theorem outputField_original_form
    (hm : MatchesMetricCoframes (C := C) g q)
    (a b : M) (θ : DifferentialForm I M 2) (x : M)
    (hx : x ∈ (extChartAt I a).source) (hb : x ∈ C.baseSet (C.indexAt b)) :
    outputField C g q a b (toEuclidean ((extChartAt I a) x))
      (((trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) a ⟨x,θ x⟩).2).compContinuousLinearMap
            toEuclidean.symm.toContinuousLinearMap) =
      ((complexCore C).localTriv (C.indexAt b)
        ⟨x,fromComplexForm C g q hm hq (mapRealTwoForm (Complex.I • Complex.ofRealCLM) θ) x⟩).2 := by
  have hbase : x ∈ (trivializationAt R4 (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx
  have hframe (r : Fin 4) :
      (trivializationAt R4 (TangentSpace I) a).symmL ℝ x
        (toEuclidean.symm (pushedFrameDirection (C := C) g q a b r
          (toEuclidean ((extChartAt I a) x)))) =
      ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1) := by
    have hi : chartInverse (I := I) a (toEuclidean ((extChartAt I a) x)) = x := by
      dsimp only [chartInverse]
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I a).left_inv hx
    have he := congrArg (fun z => (trivializationAt R4 (TangentSpace I) a).continuousLinearMapAt ℝ z
      (((q (C.indexAt b) z).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))) hi
    have he' := congrArg (fun v : R4 => (trivializationAt R4 (TangentSpace I) a).symmL ℝ x v) he
    dsimp only [pushedFrameDirection,frameChartDirection,chartESectionRepr]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact he'.trans ((trivializationAt R4 (TangentSpace I) a).symmL_continuousLinearMapAt
      (R := ℝ) hbase _)

  change _ = ((complexCore C).localTriv (C.indexAt b)
    ⟨x,fiberEquiv C g q x (mapRealTwoForm (Complex.I • Complex.ofRealCLM) θ x)⟩).2
  rw [localTriv_fiberEquiv C g q hm _ x hb,tangentCoordinatesEquiv_apply]
  ext p
  rw [outputField_apply]
  change Complex.I * (_ : ℝ) = Complex.I * (θ x ![
    ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairFirst p) 1),
    ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairSecond p) 1)] : ℂ)
  rw [continuousAlternatingMap_trivializationAt_apply]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  congr 1
  funext i
  fin_cases i
  · exact hframe (pairFirst p)
  · exact hframe (pairSecond p)

include hq in
/-- Genuine compact extension of the actual output field, with one fixed
neighborhood of the compact set and no variable covector in its construction. -/
theorem exists_compact_outputField (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ∃ T : EuStd → U2 →L[ℝ] C6, ContDiff ℝ ∞ T ∧ HasCompactSupport T ∧
      T =ᶠ[𝓝ˢ K] outputField C g q a b := by
  exact ⟨CoefficientExtension.compactExtension hK (isOpen_chartCoefficientDomain a b) hKΩ _,
    CoefficientExtension.contDiff_compactExtension hK (isOpen_chartCoefficientDomain a b) hKΩ
      (outputField_contDiffOn C g q hq a b),
    CoefficientExtension.hasCompactSupport_compactExtension hK (isOpen_chartCoefficientDomain a b) hKΩ _,
    CoefficientExtension.compactExtension_eventuallyEq hK (isOpen_chartCoefficientDomain a b) hKΩ _⟩

include hq in
/-- The true compact output-frame conversion preserves all words through three
with one constant before the variable coordinate two-form. No fourth output
or fifth input word is used. -/
theorem exists_compact_outputField_word_bound (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ∃ T : EuStd → U2 →L[ℝ] C6, ContDiff ℝ ∞ T ∧ HasCompactSupport T ∧
      T =ᶠ[𝓝ˢ K] outputField C g q a b ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ (f : EuStd → U2), ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ N : ℝ, 0 ≤ N → FiniteWordEmbeddings.WordL2Bound 3 f N →
          FiniteWordEmbeddings.WordL2Bound 3 (fun y => T y (f y)) (L*N) := by
  obtain ⟨T,hT,hTc,he⟩ := exists_compact_outputField C g q hq a b hK hKΩ
  exact ⟨T,hT,hTc,he,exists_uniform_fixed_third_word_bound T hT hTc⟩

end IndexTheory.Index.MetricExteriorOutput4

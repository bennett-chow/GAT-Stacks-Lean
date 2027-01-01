import IndexTheory.Index.MetricTransitionTransport
import IndexTheory.Index.HermitianSectionWordNormH3
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBoundStrict
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.TransportedH3Piece
open Bundle Set Filter Function MeasureTheory Manifold
open MetricComplexCotangent MetricCoefficientTransition
open HermitianSectionChartL2 HermitianSectionL2 HermitianSectionWordNormH3
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff ENNReal

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- Actual global coframe coordinates, before restriction to a bundle chart. -/
def frameValue (b x : M) (v : Q.complexCore.Fiber x) : C4 :=
  Q.complexCore.coordChange (Q.indexAt x) (Q.indexAt b) x v

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The chosen real frame transition acts on the actual real component. -/
theorem frameValue_transition (b c x : M) (v : Q.complexCore.Fiber x) :
    realPart (frameValue Q c x v) =
      Q.realTransition (Q.indexAt b) (Q.indexAt c) x (realPart (frameValue Q b x v)) := by
  change realPart (complexify (Q.realTransition (Q.indexAt x) (Q.indexAt c) x) v) =
    Q.realTransition (Q.indexAt b) (Q.indexAt c) x
      (realPart (complexify (Q.realTransition (Q.indexAt x) (Q.indexAt b) x) v))
  rw [← Q.realTransition_comp (Q.indexAt x) (Q.indexAt b) (Q.indexAt c) x,
    complexify_comp]
  change realPart (complexify (Q.realTransition (Q.indexAt b) (Q.indexAt c) x)
    (complexify (Q.realTransition (Q.indexAt x) (Q.indexAt b) x) v)) = _
  rw [complexify_apply, realPart_combine]

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On its actual bundle chart the linear coordinate map has the same genuine
metric frame value. -/
theorem linearMapAt_eq_frameValue (b x : M) (hx : x ∈ Q.baseSet (Q.indexAt b))
    (v : Q.complexCore.Fiber x) :
    (trivializationAt C4 Q.complexCore.Fiber b).linearMapAt ℂ x v =
      frameValue Q b x v := by
  rw [(trivializationAt C4 Q.complexCore.Fiber b).coe_linearMapAt_of_mem (R := ℂ) hx]
  rfl

private theorem realPart_smul (r : ℝ) (z : C4) : realPart (r • z) = r • realPart z := by
  ext i
  change (r • z i).re = r * (z i).re
  exact Complex.smul_re r (z i)

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Actual chart values at a genuine base-chart image. -/
theorem chart_at_image (a b x : M) (ρ : M → ℝ)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber)
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ Q.baseSet (Q.indexAt b)) :
    chartCoordinatesLinear I a b ρ s (toEuclidean (extChartAt I a x)) =
      ρ x • frameValue Q b x (s x) := by
  have hx : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hxa
  have hy : toEuclidean (extChartAt I a x) ∈ chartTargetEuclid (I := I) a :=
    ⟨extChartAt I a x, (extChartAt I a).map_source hx, rfl⟩
  change pushed I a (cutoffCoordinates I b ρ s) _ = _
  rw [pushed_apply_of_mem I a _ hy, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I a).left_inv hx]
  change ρ x • _ = _
  rw [linearMapAt_eq_frameValue Q b x hxb]

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On the genuine overlap, the cutoff product has the actual source-to-target
metric frame action. The source cutoff is retained without division. -/
theorem chart_product_transition_at (a b c d x : M) (χ ρ : M → ℝ)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber)
    (hxa : x ∈ (chartAt H a).source) (hxc : x ∈ (chartAt H c).source)
    (hxb : x ∈ Q.baseSet (Q.indexAt b)) (hxd : x ∈ Q.baseSet (Q.indexAt d)) :
    realPart (chartCoordinatesLinear I a b (fun x => χ x * ρ x) s
      (toEuclidean (extChartAt I a x))) =
    χ x • Q.realTransition (Q.indexAt d) (Q.indexAt b) x
      (realPart (chartCoordinatesLinear I c d ρ s (toEuclidean (extChartAt I c x)))) := by
  rw [chart_at_image Q a b x _ s hxa hxb, chart_at_image Q c d x _ s hxc hxd,
    realPart_smul, realPart_smul, map_smul, smul_smul, frameValue_transition Q d b x]

/-- The target cutoff is part of the extended matrix coefficient. -/
def targetEntry (a b d : M) (χ : M → ℝ) {Ω K : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω ∩ frameDomain Q toEuclidean a (Q.indexAt d) (Q.indexAt b))
    (rc : Fin 4 × Fin 4) (y : E) : ℝ :=
  pushed I a χ y * extendedEntry Q toEuclidean a (Q.indexAt d) (Q.indexAt b) hK hΩ hKΩ rc y

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem chart_at_image_raw (a b x : M) (ρ : M → ℝ)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber)
    (hxa : x ∈ (chartAt H a).source) :
    chartCoordinatesLinear I a b ρ s (toEuclidean (extChartAt I a x)) =
      ρ x • (trivializationAt C4 Q.complexCore.Fiber b).linearMapAt ℂ x (s x) := by
  have hx : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hxa
  have hy : toEuclidean (extChartAt I a x) ∈ chartTargetEuclid (I := I) a :=
    ⟨extChartAt I a x, (extChartAt I a).map_source hx, rfl⟩
  change pushed I a (cutoffCoordinates I b ρ s) _ = _
  rw [pushed_apply_of_mem I a _ hy, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I a).left_inv hx]
  rfl

omit [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private theorem pushed_at_image (a x : M) (χ : M → ℝ)
    (hxa : x ∈ (chartAt H a).source) :
    pushed I a χ (toEuclidean (extChartAt I a x)) = χ x := by
  have hx : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hxa
  have hy : toEuclidean (extChartAt I a x) ∈ chartTargetEuclid (I := I) a :=
    ⟨extChartAt I a x, (extChartAt I a).map_source hx, rfl⟩
  rw [pushed_apply_of_mem I a _ hy, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I a).left_inv hx]

omit [CompactSpace M] [T2Space M] in
/-- Global exact equality for the actual transported cutoff piece. The
extension is tested only where BOTH original cutoffs are nonzero. -/
theorem targetEntry_piece_eq (a b c d : M) (χ ρ : M → ℝ)
    (hχb : tsupport χ ⊆ Q.baseSet (Q.indexAt b))
    (hρd : tsupport ρ ⊆ Q.baseSet (Q.indexAt d))
    {Ω Ω' : Set E} (hΩ : IsOpen Ω)
    (hΩoverlap : Ω ⊆ chartOverlapEuclid (I := I) a c)
    (Φ : SmoothDiffeoBoundedAtOrder (Module.finrank ℝ R4) Ω Ω' 3)
    (hΦ : ∀ y ∈ Ω, Φ.toFun y = chartTransitionEuclid (I := I) a c y)
    (hK : IsCompact ((fun x => toEuclidean (extChartAt I a x)) '' (tsupport χ ∩ tsupport ρ)))
    (hKΩ : ((fun x => toEuclidean (extChartAt I a x)) '' (tsupport χ ∩ tsupport ρ)) ⊆
      Ω ∩ frameDomain Q toEuclidean a (Q.indexAt d) (Q.indexAt b))
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (r : Fin 4) :
    (fun y => (chartCoordinatesLinear I a b (fun x => χ x * ρ x) s y r).re) =
      fun y => ∑ q : Fin 4, targetEntry Q a b d χ hK hΩ hKΩ (r,q) y *
        (chartCoordinatesLinear I c d ρ s (Φ.toFun y) q).re := by
  funext y
  by_cases hy : y ∈ Ω
  · obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := hΩoverlap hy
    have htrans := hΦ _ hy
    rw [chartTransitionEuclid_eq_chartα_image a c hx.1] at htrans
    simp only [htrans, targetEntry, pushed_at_image a x χ hx.1]
    by_cases hχ : χ x = 0
    · rw [chart_at_image_raw Q a b x _ s hx.1]
      simp only [hχ, zero_mul, zero_smul, PiLp.zero_apply, Complex.zero_re, Finset.sum_const_zero]
    by_cases hρ : ρ x = 0
    · rw [chart_at_image_raw Q a b x _ s hx.1, chart_at_image_raw Q c d x _ s hx.2]
      simp only [hρ, mul_zero, zero_smul, PiLp.zero_apply, Complex.zero_re, Finset.sum_const_zero]
    have hxK : x ∈ tsupport χ ∩ tsupport ρ :=
      ⟨subset_tsupport _ hχ, subset_tsupport _ hρ⟩
    have he := chart_product_transition_at Q a b c d x χ ρ s hx.1 hx.2
      (hχb hxK.1) (hρd hxK.2)
    have her := congrArg (fun v : R4 => v r) he
    change (chartCoordinatesLinear I a b (fun x => χ x * ρ x) s
      (toEuclidean (extChartAt I a x)) r).re = _ at her
    rw [her]
    change χ x * (Q.realTransition (Q.indexAt d) (Q.indexAt b) x
      (realPart (chartCoordinatesLinear I c d ρ s (toEuclidean (extChartAt I c x))))) r = _
    rw [realTransition_apply_row Q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [(extendedEntry_eventuallyEq Q toEuclidean a (Q.indexAt d) (Q.indexAt b)
      hK hΩ hKΩ (r,q)).self_of_nhdsSet ⟨x,hxK,rfl⟩]
    have hxa : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hx.1
    simp only [entry, ContinuousLinearEquiv.symm_apply_apply, (extChartAt I a).left_inv hxa]
    exact (mul_assoc _ _ _).symm
  · have hzero : chartCoordinatesLinear I a b (fun x => χ x * ρ x) s y = 0 := by
      apply notMem_support.mp
      intro hs
      have hsupport : tsupport (cutoffCoordinates I b (fun x => χ x * ρ x) s) ⊆
          tsupport χ ∩ tsupport ρ := fun x hx =>
        ⟨tsupport_mul_subset_left (cutoffCoordinates_tsupport I b _ s hx),
          tsupport_mul_subset_right (cutoffCoordinates_tsupport I b _ s hx)⟩
      exact hy (hKΩ (pushed_support_subset I a hsupport hs)).1
    rw [hzero]
    change (0 : ℝ) = _
    symm
    apply Finset.sum_eq_zero
    intro q _
    have hnot : y ∉ tsupport (extendedEntry Q toEuclidean a (Q.indexAt d) (Q.indexAt b)
        hK hΩ hKΩ (r,q)) := by
      intro hs
      exact hy ((CoefficientExtension.tsupport_compactExtension_subset hK
        (hΩ.inter (isOpen_frameDomain Q toEuclidean a (Q.indexAt d) (Q.indexAt b)))
        hKΩ _ hs).1)
    simp only [targetEntry, image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

private theorem sum_bound {n : ℕ} (D : Fin n → ℝ) (hD : ∀ q, 0 ≤ D q)
    (N : ℝ≥0∞) (u : Fin n → ℝ≥0∞) (hu : ∀ q, u q ≤ ENNReal.ofReal (D q) * N) :
    ∑ q, u q ≤ ENNReal.ofReal (1 + ∑ q, D q) * N := by
  calc
    ∑ q, u q ≤ ∑ q, ENNReal.ofReal (D q) * N := Finset.sum_le_sum (fun q _ => hu q)
    _ = ENNReal.ofReal (∑ q, D q) * N := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun q _ => hD q)]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

private theorem mul_factor (A B : ℝ) (hA : 0 ≤ A) (N : ℝ≥0∞) :
    ENNReal.ofReal A * (ENNReal.ofReal B * N) = ENNReal.ofReal (A * B) * N := by
  rw [ENNReal.ofReal_mul hA, mul_assoc]

omit [T2Space M] in
/-- A genuine target-cutoff/source-defining-cutoff piece of an original metric
cotangent section has scalar W3,2 norm bounded by its defining input component norms.
The chart diffeomorphism, compact transition extensions and source buffer are
constructed before the section. No cutoff division or coordinate identity is
assumed. -/
theorem exists_actual_defining_piece_bound
    {J : Type*} (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (j : J) (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (r : Fin 4),
      MemWkp 3 2 (fun y => (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y r).re) univ ∧
      iteratedWeakSobolevNorm 3 2
        (fun y => (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y r).re) univ ≤
        ENNReal.ofReal C * ∑ q : Fin 4, iteratedWeakSobolevNorm 3 2
          (fun y => (chartCoordinatesLinear I (a j) (b j) (ρ j) s y q).re) univ := by
  classical
  have : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩
  let K : Set M := tsupport χ ∩ tsupport (ρ j)
  have hK : IsCompact K := (isClosed_tsupport χ).isCompact.inter_right (isClosed_tsupport _)
  have hKc : K ⊆ (chartAt H c).source := fun x hx => hχc hx.1
  have hKa : K ⊆ (chartAt H (a j)).source := fun x hx => ha j hx.2
  obtain ⟨Ω, Ω', hΩ, hΩ', _hΩt, _hΩ't, hΩo, _hΩ'o, hKΩbase, Φ, hΦ, _hΦinv⟩ :=
    chartTransition_smoothDiffeoBoundedAtOrder_strict (I := I) c (a j) hK hKc hKa 3
  have hL : IsCompact ((fun x => toEuclidean (extChartAt I c x)) '' K) := by
    have ht := (image_extChartAt_compact_subset_target_of_subset (I := I) hK hKc).1
    simpa only [Set.image_image] using ht.image toEuclidean.continuous
  have hLD : ((fun x => toEuclidean (extChartAt I c x)) '' K) ⊆
      frameDomain Q toEuclidean c (Q.indexAt (b j)) (Q.indexAt d) := by
    rintro y ⟨x,hx,rfl⟩
    apply (mem_frameDomain Q toEuclidean c (Q.indexAt (b j)) (Q.indexAt d) _).mpr
    have hxs : x ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hKc hx
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨(extChartAt I c).map_source hxs, ?_⟩
    rw [(extChartAt I c).left_inv hxs]
    exact ⟨hb j hx.2, hχd hx.1⟩
  have hLΩ : ((fun x => toEuclidean (extChartAt I c x)) '' K) ⊆
      Ω ∩ frameDomain Q toEuclidean c (Q.indexAt (b j)) (Q.indexAt d) :=
    fun y hy => ⟨hKΩbase hy, hLD hy⟩
  obtain ⟨A,hA,hAb⟩ := exists_actual_matrix_transport_bound Q toEuclidean c
    (Q.indexAt (b j)) (Q.indexAt d) hΩ hΩ' Φ 3 (by omega) hL hLΩ
  have hχp : ContDiff ℝ ∞ (pushed I c χ) := contDiff_pushed I c
    (isClosed_tsupport χ).isCompact hχc (Subset.refl _) hχ
  have hχpc : HasCompactSupport (pushed I c χ) := pushed_hasCompactSupport I c
    (isClosed_tsupport χ).isCompact hχc (Subset.refl _)
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨D,hD,hDb⟩ := exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hχp hχpc 3
  obtain ⟨B,hB,hBb⟩ := wkpNorm_smul_smooth_bounded_le 3 hp hpt isOpen_univ hχp hD
    (fun k hk y _ => hDb y k hk)
  refine ⟨B * A, mul_pos hB hA, ?_⟩
  intro s r
  let L (q : Fin 4) : C4 →L[ℝ] ℝ := Complex.reCLM.comp ((EuclideanSpace.proj q).restrictScalars ℝ)
  let u : Fin 4 → E → ℝ := fun q y => (chartCoordinatesLinear I (a j) (b j) (ρ j) s y q).re
  have hu : ∀ q, ContDiff ℝ ∞ (u q) := fun q => (L q).contDiff.comp
    (chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s)
  have huc : ∀ q, HasCompactSupport (u q) := fun q =>
    (chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) s).comp_left (L q).map_zero
  have hm := hAb u hu huc r
  have heq := targetEntry_piece_eq Q c d (a j) (b j) χ (ρ j) hχd (hb j)
    hΩ hΩo Φ hΦ hL hLΩ s r
  have heq' : (fun y => (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y r).re) =
      fun y => pushed I c χ y * ∑ q, extendedEntry Q toEuclidean c
        (Q.indexAt (b j)) (Q.indexAt d) hL hΩ hLΩ (r,q) y * u q (Φ.toFun y) := by
    exact heq.trans (funext (fun y => by simp only [targetEntry, Finset.mul_sum, mul_assoc]; rfl))
  have hproduct : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => χ x * ρ j x) := hχ.mul (ρ j).contMDiff
  have hpa : tsupport (fun x => χ x * ρ j x) ⊆ (chartAt H c).source := (tsupport_mul_subset_left (f := χ) (g := fun x => ρ j x)).trans hχc
  have hpb : tsupport (fun x => χ x * ρ j x) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet := (tsupport_mul_subset_left (f := χ) (g := fun x => ρ j x)).trans hχd
  have hf : ContDiff ℝ ∞ (fun y => (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y r).re) :=
    (L r).contDiff.comp (chartCoordinates_contDiff I c d hproduct hpa hpb s)
  have hfc : HasCompactSupport (fun y => (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y r).re) :=
    (chartCoordinates_hasCompactSupport I c d hpa s).comp_left (L r).map_zero
  refine ⟨MemWkp_of_smooth_compactSupport isOpen_univ hf hfc (subset_univ _) hp 3, ?_⟩
  have hmul := hBb hm.1
  have houtbound := (congrArg (fun f : E → ℝ => iteratedWeakSobolevNorm 3 2 f univ) heq').le.trans hmul
  calc
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal A * ∑ q, iteratedWeakSobolevNorm 3 2 (u q) univ) :=
      houtbound.trans (mul_le_mul_right hm.2 _)
    _ = _ := mul_factor B A hB.le _


/-- The actual transported piece is uniformly controlled by the literal original H3 norm. -/
theorem exists_actual_defining_piece_H3_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (j : J) (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (r : Fin 4),
      MemWkp 3 2 (fun y => (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y r).re) univ ∧
      iteratedWeakSobolevNorm 3 2
        (fun y => (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y r).re) univ ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
          (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ := by
  classical
  have hgeo := exists_actual_defining_piece_bound Q ρ a b ha hb j c d hχ hχc hχd
  let A := hgeo.choose
  have hA := hgeo.choose_spec.1
  have hAb := hgeo.choose_spec.2
  let L (q : Fin 4) : C4 →L[ℝ] ℝ := Complex.reCLM.comp ((EuclideanSpace.proj q).restrictScalars ℝ)
  let N : ℝ := ∑ k ∈ Finset.range 4, (Fintype.card (Fin k → Fin (Module.finrank ℝ R4)) : ℝ)
  let C : ℝ := 1 + ∑ q : Fin 4, ‖L q‖ * N
  have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hC : 0 < C := by
    have ht : 0 ≤ ∑ q : Fin 4, ‖L q‖ * N := Finset.sum_nonneg (fun q _ => mul_nonneg (norm_nonneg _) hN)
    exact add_pos_of_pos_of_nonneg zero_lt_one ht
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  intro s r
  have ht := hAb s r
  have hsumb := sum_bound (fun q => ‖L q‖ * N) (fun q => mul_nonneg (norm_nonneg _) hN)
    (ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber)
      I g ρ a b ha hb s‖)
    (fun q => iteratedWeakSobolevNorm 3 2
      (fun y => (chartCoordinatesLinear I (a j) (b j) (ρ j) s y q).re) univ)
    (fun q => (defining_scalar_weakSobolev_le_H3 (F := C4) (V := Q.complexCore.Fiber)
      I g ρ a b ha hb (L q) s j).2)
  refine ⟨ht.1, ?_⟩
  calc
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal C * ENNReal.ofReal
        ‖HermitianSectionH3.smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖) :=
      ht.2.trans (mul_le_mul_right hsumb _)
    _ = _ := mul_factor A C hA.le _

end IndexTheory.Index.TransportedH3Piece
#lint- only unusedArguments simpNF checkType synTaut

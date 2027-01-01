import IndexTheory.Index.MetricExteriorPieceBound4
import IndexTheory.Index.MetricSelfDualH3Bound4
import IndexTheory.Index.HermitianSectionNestedCutoff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SmoothDPlusH4Bound4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Integral.Measure
open Spin4 Spin4.ChartCoefficients4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 SmoothDPlus4 MetricExteriorPieceBound4 MetricExteriorOutput4
open ExteriorFrameWordBound ExteriorCoordinateBound
open MetricCotangentFiniteWordBounds HermitianSectionChartL2
open HermitianSectionL2 FiniteWordEmbeddings OrderedWordNorm FiniteMixedProducts
open scoped Manifold ContDiff Topology ENNReal
section SumWords
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem ordered_sum {T F : Type*} [Fintype T]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : T → E → F) (hf : ∀ t, ContDiff ℝ ∞ (f t)) :
    ∀ k (α : Fin k → Fin d),
      orderedPartial k α (fun x => ∑ t, f t x) =
        fun x => ∑ t, orderedPartial k α (f t) x := by
  intro k
  induction k generalizing f with
  | zero => intros; rfl
  | succ k ih =>
    intro α
    have he : (fun x => fderiv ℝ (fun y => ∑ t, f t y) x
        (EuclideanSpace.single (α 0) 1)) =
        fun x => ∑ t, fderiv ℝ (f t) x (EuclideanSpace.single (α 0) 1) := by
      funext x
      simpa only [sum_apply] using congrArg
        (fun L : E →L[ℝ] F => L (EuclideanSpace.single (α 0) 1))
        (fderiv_fun_sum (fun t _ => (hf t).differentiable (by simp) x))
    change orderedPartial k _ _ = _
    rw [he]
    exact ih _ (fun t => ((hf t).fderiv_right (by simp)).clm_apply contDiff_const) _

private theorem finite_l2_bound {T F : Type*} [Fintype T]
    [NormedAddCommGroup F]
    (v : T → E → F) (hv : ∀ t, MemLp (v t) 2 volume)
    (N : T → ℝ) (hN : ∀ t, l2Size (v t) ≤ N t) :
    MemLp (fun x => ∑ t, v t x) 2 volume ∧
      l2Size (fun x => ∑ t, v t x) ≤ ∑ t, N t := by
  have hm : MemLp (fun x => ∑ t, v t x) 2 volume :=
    memLp_finsetSum Finset.univ (fun t _ => hv t)
  refine ⟨hm, ?_⟩
  have he : eLpNorm (∑ t, v t) 2 volume ≤ ∑ t, eLpNorm (v t) 2 volume :=
    eLpNorm_sum_le (by norm_num)
  have hn := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr (fun t _ => (hv t).ne)) he
  have hs : (∑ t, eLpNorm (v t) 2 volume).toReal =
      ∑ t, (eLpNorm (v t) 2 volume).toReal :=
    ENNReal.toReal_sum (fun t _ => (hv t).ne)
  rw [hs] at hn
  have heq : (∑ t, v t) = (fun x => ∑ t, v t x) := by
    funext x
    exact Finset.sum_apply x Finset.univ v
  rw [heq] at hn
  have hn' : l2Size (fun x => ∑ t, v t x) ≤ ∑ t, l2Size (v t) := by
    exact hn
  exact hn'.trans (Finset.sum_le_sum (fun t _ => hN t))


private theorem sum_word_bound {T F : Type*} [Fintype T]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : T → E → F) (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hc : ∀ t, HasCompactSupport (f t)) (N : T → ℝ)
    (hb : ∀ t, WordL2Bound 3 (f t) (N t)) :
    WordL2Bound 3 (fun x => ∑ t, f t x) (∑ t, N t) := by
  intro k hk v
  rw [ordered_sum f hf]
  exact (finite_l2_bound _ (fun t => memLp_orderedPartial k v (hf t) (hc t)) _
    (fun t => hb t k hk v)).2

private theorem word_bound_of_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {N : ℝ} (he : f = g) (hb : WordL2Bound 3 g N) :
    WordL2Bound 3 f N := he.symm ▸ hb
end SumWords

private theorem finite_reconstruct_bound {S A J : Type*} [Fintype J]
    (T : S → A) (size : S → ℝ) (hn : ∀ s, 0 ≤ size s)
    (outSize : A → ℝ) (words : J → A → ℝ → Prop)
    (hmono : ∀ j a x y, x ≤ y → words j a x → words j a y)
    (hw : ∀ j, ∃ K : ℝ, 0 ≤ K ∧ ∀ s, words j (T s) (K * size s))
    (hr : ∃ A : ℝ, 0 ≤ A ∧ ∀ a N, (∀ j, words j a N) → outSize a ≤ A*N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, outSize (T s) ≤ K * size s := by
  classical
  choose K hK hw using hw
  obtain ⟨A,hA,hr⟩ := hr
  refine ⟨A * (∑ j, K j), mul_nonneg hA (Finset.sum_nonneg (fun j _ => hK j)),?_⟩
  intro s
  have hwords (j : J) : words j (T s) ((∑ i, K i) * size s) :=
    hmono j (T s) _ _ (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ j)) (hn s)) (hw j s)
  exact (hr (T s) _ hwords).trans_eq (mul_assoc A (∑ i, K i) _).symm

private theorem compose_size_bounds {S A B : Type*} (T : S → A) (P : A → B)
    (nS : S → ℝ) (nA : A → ℝ) (nB : B → ℝ)
    (hT : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, nA (T s) ≤ K * nS s)
    (hP : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, nB (P a) ≤ K * nA a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, nB (P (T s)) ≤ K * nS s := by
  obtain ⟨A,hA,hT⟩ := hT
  obtain ⟨B,hB,hP⟩ := hP
  exact ⟨B*A,mul_nonneg hB hA,fun s => (hP (T s)).trans
    ((mul_le_mul_of_nonneg_left (hT s) hB).trans_eq (mul_assoc B A _).symm)⟩

private theorem replace_size_bound {S : Type*} (outSize size size' : S → ℝ)
    (he : ∀ s, size s = size' s)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, outSize s ≤ K * size s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, outSize s ≤ K * size' s := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun s => (h s).trans_eq (congrArg (fun x => K*x) (he s))⟩

local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The genuine physical imaginary exterior derivative on original smooth
covectors, in the metric C6 bundle, before positive-star projection. -/
def exteriorLinear : SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    ContMDiffSection I C6 ∞ (complexCore C).Fiber where
  toFun α := fromComplexForm C g q hm hq (imaginaryExterior α)
  map_add' α β := by
    ext x
    change fiberEquiv C g q x (imaginaryExterior (α+β) x) = _
    rw [imaginaryExterior_add]
    exact map_add (fiberEquiv C g q x) _ _
  map_smul' r α := by
    ext x
    change fiberEquiv C g q x (imaginaryExterior (r • α) x) = _
    rw [imaginaryExterior_smul]
    exact LinearMapClass.map_smul_of_tower (fiberEquiv C g q x) r _

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
@[simp] theorem exteriorLinear_apply (α : SmoothRealOneForm (I := I) (M := M)) :
    exteriorLinear C g q hm hq α = fromComplexForm C g q hm hq (imaginaryExterior α) := rfl


omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
private theorem euclideanOneForm_scalar (c : M) (η : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (y : EuStd) :
    euclideanOneForm c (η • α) y =
      η (chartInverse (I := I) c y) • euclideanOneForm c α y := by
  ext v
  simp only [euclideanOneForm,coordinateOneForm,continuousAlternatingMap_trivializationAt_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,DifferentialForm.ofCotangent_apply,
    ContinuousAlternatingMap.smul_apply]
  rfl

omit [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
private theorem exterior_coordinate (c b : M)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M)
    (hx : x ∈ (extChartAt I c).source) (hb : x ∈ C.baseSet (C.indexAt b)) :
    ((complexCore C).localTriv (C.indexAt b) ⟨x,exteriorLinear C g q hm hq α x⟩).2 =
      outputField C g q c b (toEuclidean ((extChartAt I c) x))
        (extDeriv (euclideanOneForm c α) (toEuclidean ((extChartAt I c) x))) :=
  ((congrArg (outputField C g q c b (toEuclidean ((extChartAt I c) x)))
    (realExterior_euclidean c α x hx)).symm.trans
      (outputField_original_form C g q hq hm c b (realExterior α) x hx hb)).symm

omit [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
private theorem nested_cutoff_chart (c b : M) (χ η : C^∞⟮I,M;ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχC : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hη : ∀ᶠ x in 𝓝ˢ (tsupport (χ : M → ℝ)), η x = 1)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    chartCoordinatesLinear (F := C6) (V := (complexCore C).Fiber) I c b χ
      (exteriorLinear C g q hm hq (η • α)) =
    chartCoordinatesLinear (F := C6) (V := (complexCore C).Fiber) I c b χ
      (exteriorLinear C g q hm hq α) := by
  change pushed I c _ = pushed I c _
  apply congrArg (pushed I c)
  funext x
  by_cases hzero : χ x = 0
  · change χ x • _ = χ x • _
    rw [hzero,zero_smul,zero_smul]
  have hs := subset_tsupport (χ : M → ℝ) hzero
  have hx : x ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hχc hs
  have hb := hχC hs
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
  have ht : Tendsto (chartInverse (I := I) c) (𝓝 (toEuclidean ((extChartAt I c) x))) (𝓝 x) := by
    simpa only [hi] using hc.tendsto
  have he : euclideanOneForm c (η • α) =ᶠ[𝓝 (toEuclidean ((extChartAt I c) x))] euclideanOneForm c α := by
    filter_upwards [ht.eventually (hη.filter_mono (nhds_le_nhdsSet hs))] with y hy
    rw [euclideanOneForm_scalar c η α y,hy,one_smul]
  change χ x • ((trivializationAt C6 (complexCore C).Fiber b).linearMapAt ℂ x _) =
    χ x • ((trivializationAt C6 (complexCore C).Fiber b).linearMapAt ℂ x _)
  rw [(trivializationAt C6 (complexCore C).Fiber b).coe_linearMapAt_of_mem (R := ℂ) hb]
  congr 1
  change ((complexCore C).localTriv (C.indexAt b) ⟨x,exteriorLinear C g q hm hq (η • α) x⟩).2 =
    ((complexCore C).localTriv (C.indexAt b) ⟨x,exteriorLinear C g q hm hq α x⟩).2
  rw [exterior_coordinate C g q hm hq c b (η • α) x hx hb,
    exterior_coordinate C g q hm hq c b α x hx hb,he.extDeriv_eq]


omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
private theorem partition_form_sum {J : Type*} [Fintype J]
    (σ : SmoothPartitionOfUnity J I M univ) (η : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    (∑ j, (η * σ j) • α) = η • α := by
  classical
  apply ContMDiffSection.ext
  intro x
  let ev : SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    { toFun := fun t => t x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (∑ j, (η * σ j) • α) = ev (η • α)
  rw [map_sum]
  change (∑ j, (η x * σ j x) • α x) = η x • α x
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hs : ∑ j, σ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using σ.sum_eq_one (mem_univ x)
  rw [hs,mul_one]

variable {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One actual output chart of the full exterior derivative is controlled by
all defining input jets through four. The cutoff buffer and finite partition
are constructed internally, with the constant before the variable form. -/
theorem exists_exterior_chart_word_bound (c b : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχC : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      WordL2Bound 3 (chartCoordinatesLinear (F := C6) (V := (complexCore C).Fiber) I c b χ
        (exteriorLinear C g q hm hq α))
        (K * originalSmoothH4Size Q σ a₀ b₀ ha₀ hb₀ (Q.fromRealForm α)) := by
  classical
  obtain ⟨η,hη,hηc,hηC,hηone,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := C6) (V := (complexCore C).Fiber) I c b χ hχc hχC
  let ηm : C^∞⟮I,M;ℝ⟯ := ⟨η,hη⟩
  let ρ (j : J) : C^∞⟮I,M;ℝ⟯ := ηm * σ j
  have hρc (j : J) : tsupport (ρ j : M → ℝ) ⊆ (chartAt H c).source :=
    (tsupport_mul_subset_left (f := η) (g := (σ j : M → ℝ))).trans hηc
  have hρQ (j : J) : tsupport (ρ j : M → ℝ) ⊆
      (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet :=
    (tsupport_mul_subset_right (f := η) (g := (σ j : M → ℝ))).trans (hb₀ j)
  have hρC (j : J) : tsupport (ρ j : M → ℝ) ⊆ C.baseSet (C.indexAt b) :=
    (tsupport_mul_subset_left (f := η) (g := (σ j : M → ℝ))).trans hηC
  choose K hK hbound using fun j => exists_cutoff_piece_word_bound C g q hm hq Q σ a₀ b₀ ha₀ hb₀
    c (b₀ j) b (ρ j) χ (hρc j) (hρQ j) (hρC j) hχc hχC
  refine ⟨∑ j, K j, Finset.sum_nonneg (fun j _ => hK j),?_⟩
  intro α
  let f (j : J) := chartCoordinatesLinear (F := C6) (V := (complexCore C).Fiber) I c b χ
    (exteriorLinear C g q hm hq (ρ j • α))
  have hf (j : J) : ContDiff ℝ ∞ (f j) := chartCoordinates_contDiff I c b χ.contMDiff hχc hχC _
  have hc (j : J) : HasCompactSupport (f j) := chartCoordinates_hasCompactSupport I c b hχc _
  have he : chartCoordinatesLinear (F := C6) (V := (complexCore C).Fiber) I c b χ
      (exteriorLinear C g q hm hq α) = fun y => ∑ j, f j y := by
    have hsum := partition_form_sum σ ηm α
    have hext := congrArg (exteriorLinear C g q hm hq) hsum
    rw [map_sum] at hext
    have hchart := congrArg (chartCoordinatesLinear (F := C6) (V := (complexCore C).Fiber) I c b χ) hext
    rw [map_sum] at hchart
    rw [← nested_cutoff_chart C g q hm hq c b χ ηm hχc hχC hηone α]
    exact hchart.symm.trans (by funext y; exact Finset.sum_apply y Finset.univ _)
  apply word_bound_of_eq he
  have hsum := sum_word_bound f hf hc
    (fun j => K j * originalSmoothH4Size Q σ a₀ b₀ ha₀ hb₀ (Q.fromRealForm α)) (fun j => hbound j α)
  simpa only [← Finset.sum_mul] using hsum


variable {L : Type*} [Fintype L]
  (τ : SmoothPartitionOfUnity L I M Set.univ) (c b : L → M)
  (hτc : ∀ j, tsupport (τ j) ⊆ (chartAt H (c j)).source)
  (hτb : ∀ j, tsupport (τ j) ⊆ C.baseSet (C.indexAt (b j)))

/-- The actual physical imaginary exterior derivative loses exactly one
finite order, from the original real cotangent H4 norm to original C6 H3.
The two defining partitions and all their chart frames remain independent. -/
theorem exists_smooth_exterior_H4_H3_bound
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
  {L : Type*} [Fintype L]
  (τ : SmoothPartitionOfUnity L I M Set.univ) (c b : L → M)
  (hτc : ∀ j, tsupport (τ j) ⊆ (chartAt H (c j)).source)
  (hτb : ∀ j, tsupport (τ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
        I g τ c b hτc hτb (exteriorLinear C g q hm hq α)‖ ≤
      K * ‖MetricCotangentH4Real.realSmoothH4 Q σ a₀ b₀ ha₀ hb₀ α‖ := by
  have hn (α : SmoothRealOneForm (I := I) (M := M)) :
      0 ≤ originalSmoothH4Size Q σ a₀ b₀ ha₀ hb₀ (Q.fromRealForm α) := by
    unfold originalSmoothH4Size
    exact norm_nonneg _
  have h := finite_reconstruct_bound
    (fun α => exteriorLinear C g q hm hq α)
    (fun α => originalSmoothH4Size Q σ a₀ b₀ ha₀ hb₀ (Q.fromRealForm α)) hn
    (fun s => ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g τ c b hτc hτb s‖)
    (fun j s N => WordL2Bound 3 (chartCoordinatesLinear (F := C6) (V := (complexCore C).Fiber)
      I (c j) (b j) (τ j) s) N)
    (fun _ _ _ _ hxy hw k hk w => (hw k hk w).trans hxy)
    (fun j => exists_exterior_chart_word_bound C g q hm hq Q σ a₀ b₀ ha₀ hb₀
      (c j) (b j) (τ j) (hτc j) (hτb j))
    (MetricTwoFormH3WordReconstruction4.exists_H3_norm_le_defining_words C g τ c b hτc hτb)
  exact replace_size_bound _ _ _ (originalSmoothH4Size_real Q σ a₀ b₀ ha₀ hb₀) h

/-- The SAME genuine smooth d-plus, with physical i and one positive-star
projection, is bounded from original real H4 to original metric C6 H3. -/
theorem exists_smooth_dPlus_H4_H3_bound
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
  {L : Type*} [Fintype L]
  (τ : SmoothPartitionOfUnity L I M Set.univ) (c b : L → M)
  (hτc : ∀ j, tsupport (τ j) ⊆ (chartAt H (c j)).source)
  (hτb : ∀ j, tsupport (τ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
        I g τ c b hτc hτb (dPlus C g q hm hq α)‖ ≤
      K * ‖MetricCotangentH4Real.realSmoothH4 Q σ a₀ b₀ ha₀ hb₀ α‖ := by
  exact compose_size_bounds (fun α => exteriorLinear C g q hm hq α)
    (MetricSelfDualSmoothProjection4.projectSection C)
    (fun α => ‖MetricCotangentH4Real.realSmoothH4 Q σ a₀ b₀ ha₀ hb₀ α‖)
    (fun s => ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g τ c b hτc hτb s‖)
    (fun s => ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g τ c b hτc hτb s‖)
    (exists_smooth_exterior_H4_H3_bound C g q hm hq Q σ a₀ b₀ ha₀ hb₀ τ c b hτc hτb)
    (MetricSelfDualH3Bound4.exists_smooth_projection_H3_bound C g τ c b hτc hτb)

end IndexTheory.Index.SmoothDPlusH4Bound4

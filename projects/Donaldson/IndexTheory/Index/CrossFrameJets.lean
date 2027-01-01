import IndexTheory.Index.CovectorOriginalChartJets4
import IndexTheory.Index.MetricCovectorFrameCoordinates4
import IndexTheory.Index.MetricCotangentOrderedRelocalization
import IndexTheory.Index.HermitianSectionNestedCutoff
import IndexTheory.Index.MetricCotangentFiniteRelocalizationH3
import Mathlib.Tactic.Linter

/-!
# Cross-frame transfer of chart jets of real one-forms

For a spin-c cocycle `C` with metric coframes `q`, the spin-frame cover
`Qc = spinMetricCover C q hq` and an arbitrary metric coframe cover `Q`, the zero-extended real
chart vectors of a cut-off one-form in the two frames differ by a smooth compactly supported
matrix field (the frame transition, cut off by a nested cutoff equal to one on the piece).
A general Leibniz bound for ordered jets then gives:

* `exists_spin_chart_jets_le_H3` (8a): third spin-frame jets are bounded by the literal `Q`-frame
  H3 norm of `Q.fromRealForm α`;
* `exists_frame_chart_jets_le_spin` (8b): fourth `Q`-frame jets are bounded by fourth spin-frame
  jets;
* `exists_spin_chart_jets_le_H4` (8c): fourth spin-frame jets are bounded by the literal `Q`-frame
  H4 norm.
-/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.CrossFrameJets
open MeasureTheory Set Filter OrderedWordNorm
open scoped ContDiff ENNReal Topology

section Product
variable {d : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "Eu" => EuclideanSpace ℝ (Fin d)

/-- The derivative in a standard coordinate direction, as in `orderedPartial`. -/
abbrev dirPartial (a : Fin d) (f : Eu → V) : Eu → V :=
  fun x => fderiv ℝ f x (EuclideanSpace.single a 1)

theorem dirPartial_contDiff {f : Eu → V} (hf : ContDiff ℝ ∞ f) (a : Fin d) :
    ContDiff ℝ ∞ (dirPartial a f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The innermost letter of an ordered word is the first derivative taken. -/
theorem orderedPartial_succ_cons (j : ℕ) (a : Fin d) (w : Fin j → Fin d) (f : Eu → V) :
    orderedPartial (j + 1) (Fin.cons a w) f = orderedPartial j w (dirPartial a f) := rfl

private theorem sum_cons_split {β : Type*} [AddCommMonoid β] (j : ℕ)
    (G : (Fin (j + 1) → Fin d) → β) :
    ∑ α, G α = ∑ a : Fin d, ∑ w : Fin j → Fin d, G (Fin.cons a w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin d) _ _ (fun p => rfl)).symm

theorem orderedJetNorm_zero (f : Eu → V) : orderedJetNorm 0 f = eLpNorm f 2 volume := by
  simp [orderedJetNorm, orderedPartial]

/-- Splitting off the innermost derivative of every nonempty word. -/
theorem orderedJetNorm_succ (k : ℕ) (f : Eu → V) :
    orderedJetNorm (k + 1) f =
      eLpNorm f 2 volume + ∑ a : Fin d, orderedJetNorm k (dirPartial a f) := by
  unfold orderedJetNorm
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp [orderedPartial]
  · rw [Finset.sum_congr rfl (fun j _ => sum_cons_split j _), Finset.sum_comm]
    rfl

theorem orderedJetNorm_mono {k l : ℕ} (h : k ≤ l) (f : Eu → V) :
    orderedJetNorm k f ≤ orderedJetNorm l f :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))

theorem eLpNorm_le_orderedJetNorm (k : ℕ) (f : Eu → V) :
    eLpNorm f 2 volume ≤ orderedJetNorm k f :=
  (orderedJetNorm_zero f).symm.le.trans (orderedJetNorm_mono (Nat.zero_le k) f)

theorem sum_dirPartial_le (k : ℕ) (f : Eu → V) :
    ∑ a : Fin d, orderedJetNorm k (dirPartial a f) ≤ orderedJetNorm (k + 1) f := by
  rw [orderedJetNorm_succ]
  exact le_add_self

theorem orderedPartial_add : ∀ (j : ℕ) (w : Fin j → Fin d) {f g : Eu → V},
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    orderedPartial j w (fun x => f x + g x) =
      fun x => orderedPartial j w f x + orderedPartial j w g x
  | 0, _, _, _, _, _ => rfl
  | j + 1, w, f, g, hf, hg => by
    have h : (fun x => fderiv ℝ (fun y => f y + g y) x (EuclideanSpace.single (w 0) 1)) =
        fun x => dirPartial (w 0) f x + dirPartial (w 0) g x := by
      funext x
      rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
      rfl
    simp only [orderedPartial]
    rw [h]
    exact orderedPartial_add j _ (dirPartial_contDiff hf _) (dirPartial_contDiff hg _)

theorem orderedJetNorm_add_le (k : ℕ) {f g : Eu → V} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    orderedJetNorm k (fun x => f x + g x) ≤ orderedJetNorm k f + orderedJetNorm k g := by
  unfold orderedJetNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  rw [orderedPartial_add j w hf hg]
  exact eLpNorm_add_le (by norm_num)

theorem dirPartial_clm_apply {B : Eu → V →L[ℝ] W} (hB : ContDiff ℝ ∞ B)
    {u : Eu → V} (hu : ContDiff ℝ ∞ u) (a : Fin d) :
    dirPartial a (fun y => B y (u y)) =
      fun y => B y (dirPartial a u y) + dirPartial a B y (u y) := by
  funext x
  change fderiv ℝ (fun y => B y (u y)) x _ = _
  rw [fderiv_clm_apply (hB.differentiable (by simp) x) (hu.differentiable (by simp) x)]
  rfl

/-- Zeroth order: a bounded continuous operator field is an L2 multiplier. -/
theorem exists_eLpNorm_clm_apply_le (B : Eu → V →L[ℝ] W) (hB : Continuous B)
    (hBc : HasCompactSupport B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Eu → V, Continuous u →
      eLpNorm (fun y => B y (u y)) 2 volume ≤ ENNReal.ofReal C * eLpNorm u 2 volume := by
  obtain ⟨C, hC⟩ := hB.bounded_above_of_compact_support hBc
  refine ⟨max C 0, le_max_right _ _, fun u hu => ?_⟩
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hB.clm_apply hu).aestronglyMeasurable
    (Eventually.of_forall fun y => ((B y).le_opNorm (u y)).trans
      (mul_le_mul_of_nonneg_right ((hC y).trans (le_max_left _ _)) (norm_nonneg _))) 2

/-- **Leibniz bound.** A smooth compactly supported operator field multiplies the ordered jet
norm of every order, with one constant chosen before the smooth input. -/
theorem exists_orderedJetNorm_clm_apply_le (k : ℕ) :
    ∀ (B : Eu → V →L[ℝ] W), ContDiff ℝ ∞ B → HasCompactSupport B →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Eu → V, ContDiff ℝ ∞ u →
        orderedJetNorm k (fun y => B y (u y)) ≤ ENNReal.ofReal K * orderedJetNorm k u := by
  induction k with
  | zero =>
    intro B hB hBc
    obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_clm_apply_le B hB.continuous hBc
    refine ⟨C, hC0, fun u hu => ?_⟩
    rw [orderedJetNorm_zero, orderedJetNorm_zero]
    exact hC u hu.continuous
  | succ k ih =>
    intro B hB hBc
    obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_clm_apply_le B hB.continuous hBc
    obtain ⟨K0, hK0, h0⟩ := ih B hB hBc
    choose K hK h using fun a : Fin d =>
      ih (dirPartial a B) (dirPartial_contDiff hB a) (hBc.fderiv_apply ℝ _)
    have hKs : 0 ≤ ∑ a, K a := Finset.sum_nonneg fun a _ => hK a
    refine ⟨C + K0 + ∑ a, K a, by positivity, fun u hu => ?_⟩
    set N := orderedJetNorm (k + 1) u with hN
    have hpiece (a : Fin d) : orderedJetNorm k (dirPartial a (fun y => B y (u y))) ≤
        ENNReal.ofReal K0 * orderedJetNorm k (dirPartial a u) + ENNReal.ofReal (K a) * N := by
      rw [dirPartial_clm_apply hB hu a]
      refine (orderedJetNorm_add_le k (hB.clm_apply (dirPartial_contDiff hu a))
        ((dirPartial_contDiff hB a).clm_apply hu)).trans
        (add_le_add (h0 _ (dirPartial_contDiff hu a)) ((h a u hu).trans ?_))
      exact mul_le_mul_right (orderedJetNorm_mono (Nat.le_succ k) u) _
    rw [orderedJetNorm_succ]
    calc eLpNorm (fun y => B y (u y)) 2 volume +
          ∑ a, orderedJetNorm k (dirPartial a (fun y => B y (u y)))
        ≤ ENNReal.ofReal C * N + ∑ a, (ENNReal.ofReal K0 * orderedJetNorm k (dirPartial a u) +
            ENNReal.ofReal (K a) * N) := by
          gcongr with a
          · exact (hC u hu.continuous).trans
              (mul_le_mul_right (eLpNorm_le_orderedJetNorm (k + 1) u) _)
          · exact hpiece a
      _ = ENNReal.ofReal C * N + ENNReal.ofReal K0 * ∑ a, orderedJetNorm k (dirPartial a u) +
            (∑ a, ENNReal.ofReal (K a)) * N := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ ENNReal.ofReal C * N + ENNReal.ofReal K0 * N + (∑ a, ENNReal.ofReal (K a)) * N := by
          gcongr
          exact sum_dirPartial_le k u
      _ = ENNReal.ofReal (C + K0 + ∑ a, K a) * N := by
          rw [ENNReal.ofReal_add (by positivity) hKs, ENNReal.ofReal_add hC0 hK0,
            ENNReal.ofReal_sum_of_nonneg fun a _ => hK a]
          ring

end Product

section Frames
open Bundle DifferentialGeometry MetricComplexCotangent CovectorChartZeroExtension4
  CovectorOriginalChartJets4 MetricCoframeJoin4 Spin4.VariationWeitzenbock4 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure Spin4
open scoped Manifold
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M}

/-- The real-part projection of the complex coordinate model, as a real continuous linear map. -/
def realPartCLM : C4 →L[ℝ] R4 :=
  LinearMap.toContinuousLinearMap
    { toFun := MetricComplexCotangent.realPart
      map_add' := by intro z w; ext i; simp [MetricComplexCotangent.realPart]
      map_smul' := by intro c z; ext i; simp [MetricComplexCotangent.realPart] }

/-- The zero-extended chart vector depends on the cutoff only through its value. -/
theorem chartZeroVector_congr {ι : Type*} (Q : MetricCoframeCover g ι) (a b : M)
    {ρ ρ' : C^∞⟮I,M;ℝ⟯} (h : ρ = ρ')
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (hb' : tsupport (ρ' : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    chartZeroVector Q a b ρ hb α = chartZeroVector Q a b ρ' hb' α := by
  subst h
  rfl

omit [IsManifold I ∞ M] in
/-- A chart zero extension evaluated at a chart image. -/
theorem pushed_at_image {F : Type*} [NormedAddCommGroup F] (a x : M) (u : M → F)
    (hx : x ∈ (chartAt H a).source) :
    pushed I a u (toEuclidean (extChartAt I a x)) = u x := by
  have hxs : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hx
  have hy : toEuclidean (extChartAt I a x) ∈ chartTargetEuclid (I := I) a :=
    ⟨extChartAt I a x, (extChartAt I a).map_source hxs, rfl⟩
  rw [pushed_apply_of_mem I a _ hy, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I a).left_inv hxs]

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- **Frame change on one piece.** For a cutoff `χ` supported in a chart and in a base set of
each of two metric coframe covers, the two zero-extended real chart vectors of `χ α` differ by
one smooth compactly supported matrix field, independent of `α`. It is the cross-cover frame
transition multiplied by a nested cutoff equal to one on the support of `χ`. -/
theorem exists_chartZeroVector_transition {ι κ : Type*}
    (S : MetricCoframeCover g ι) (T : MetricCoframeCover g κ) (c b d : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχb : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 S.complexCore.Fiber b).baseSet)
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 T.complexCore.Fiber d).baseSet) :
    ∃ A : EuStd → R4 →L[ℝ] R4, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      ∀ α : SmoothRealOneForm (I := I) (M := M),
        chartZeroVector T c d χ hχd α = fun y => A y (chartZeroVector S c b χ hχb α y) := by
  classical
  have hΩ : IsOpen ((chartAt H c).source ∩ (S.baseSet (S.indexAt b) ∩ T.baseSet (T.indexAt d))) :=
    (chartAt H c).open_source.inter ((S.isOpen_baseSet _).inter (T.isOpen_baseSet _))
  obtain ⟨η, hη, -, hηΩ, hη1, -⟩ := NestedChartCutoff.exists_smooth_cutoff_of_compact_subset I
    (isClosed_tsupport (χ : M → ℝ)).isCompact hΩ (fun x hx => ⟨hχc hx, hχb hx, hχd hx⟩)
  have hηone : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1 := fun x hx => hη1.self_of_nhdsSet x hx
  let ηs : C^∞⟮I,M;ℝ⟯ := ⟨η, hη⟩
  have hηc : tsupport η ⊆ (chartAt H c).source := fun x hx => (hηΩ hx).1
  have hηd : tsupport (ηs : M → ℝ) ⊆ (trivializationAt C4 T.complexCore.Fiber d).baseSet :=
    fun x hx => (hηΩ hx).2.2
  have hprod : ηs * χ = χ := by
    ext x
    change η x * χ x = χ x
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · rw [hηone x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  obtain ⟨R, hR⟩ : ∃ R : M → R4 →L[ℝ] R4,
      R = (joined S T).realTransition (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) := ⟨_, rfl⟩
  have hRs : ContMDiffOn I 𝓘(ℝ, R4 →L[ℝ] R4) ∞ R
      (S.baseSet (S.indexAt b) ∩ T.baseSet (T.indexAt d)) :=
    hR ▸ mixed_transition_contMDiffOn S T (S.indexAt b) (T.indexAt d)
  have hu_supp : tsupport (fun x => η x • R x) ⊆ tsupport η := by
    apply closure_mono
    intro x hx h0
    exact hx (show η x • R x = 0 by rw [h0]; exact zero_smul ℝ (R x))
  have hu : ContMDiff I 𝓘(ℝ, R4 →L[ℝ] R4) ∞ (fun x => η x • R x) := by
    apply contMDiff_of_tsupport
    intro x hx
    have hxΩ := hηΩ (hu_supp hx)
    exact hη.contMDiffAt.smul
      (hRs.contMDiffAt (((S.isOpen_baseSet _).inter (T.isOpen_baseSet _)).mem_nhds hxΩ.2))
  have hK : IsCompact (tsupport η) := (isClosed_tsupport η).isCompact
  have hAs : ContDiff ℝ ∞ (pushed I c (fun x => η x • R x)) :=
    contDiff_pushed I c hK hηc hu_supp hu
  have hAc : HasCompactSupport (pushed I c (fun x => η x • R x)) :=
    pushed_hasCompactSupport I c hK hηc hu_supp
  refine ⟨pushed I c (fun x => η x • R x), hAs, hAc, ?_⟩
  intro α
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) c
  · obtain ⟨z, hz, rfl⟩ := hy
    have hx : (extChartAt I c).symm z ∈ (chartAt H c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target hz
    have he := CovectorCrossCoverCoordinates4.chart_product_transition S T c b c d _ ηs χ hχb hηd
      α hx hx
    rw [← hR, ← chartZeroVector_congr T c d hprod.symm hχd (tsupport_mul_subset_left.trans hηd) α,
      (extChartAt I c).right_inv hz] at he
    have hp := pushed_at_image (I := I) c _ (fun x => η x • R x) hx
    rw [(extChartAt I c).right_inv hz] at hp
    rw [he, hp]
    rfl
  · rw [show chartZeroVector T c d χ hχd α y = 0 from pushed_apply_of_notMem I c _ hy,
      pushed_apply_of_notMem I c _ hy]
    rfl

section Spin
variable {ι κ : Type*} (C : SpinCCocycle4 I M ι)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (Q : MetricCoframeCover g κ)

/-- **(8b).** The fourth `Q`-frame jets of a cut-off one-form are bounded by its fourth
spin-frame jets, with one constant chosen before the form. -/
theorem exists_frame_chart_jets_le_spin (c b' d : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      orderedJetNorm 4 (chartZeroVector Q c d χ hχd α) ≤
        ENNReal.ofReal K * orderedJetNorm 4
          (chartZeroVector (MetricCovectorFrameCoordinates4.spinMetricCover C q hq)
            c b' χ hχb α) := by
  obtain ⟨A, hA, hAc, hAeq⟩ := exists_chartZeroVector_transition
    (MetricCovectorFrameCoordinates4.spinMetricCover C q hq) Q c b' d χ hχc hχb hχd
  obtain ⟨K, hK, hKb⟩ := exists_orderedJetNorm_clm_apply_le 4 A hA hAc
  refine ⟨K, hK, fun α => ?_⟩
  rw [hAeq α]
  exact hKb _ (chartZeroVector_regular (MetricCovectorFrameCoordinates4.spinMetricCover C q hq)
    c b' χ hχc hχb α).1

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The spin-frame chart vector is the transported real part of the `Q`-frame complex chart
coordinates. -/
private theorem spin_chart_eq_comp (c b' d : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (A : EuStd → R4 →L[ℝ] R4)
    (hAeq : ∀ α : SmoothRealOneForm (I := I) (M := M),
      chartZeroVector (MetricCovectorFrameCoordinates4.spinMetricCover C q hq) c b' χ hχb α =
        fun y => A y (chartZeroVector Q c d χ hχd α y))
    (α : SmoothRealOneForm (I := I) (M := M)) :
    chartZeroVector (MetricCovectorFrameCoordinates4.spinMetricCover C q hq) c b' χ hχb α =
      fun y => (A y).comp realPartCLM (chartCoordinatesLinear I c d χ (Q.fromRealForm α) y) := by
  rw [hAeq α]
  funext y
  rw [← chart_real_part Q c d χ hχd α y]
  rfl

/-- Spin-frame jets are bounded by any bound of the `Q`-frame complex chart jets, with the
constant multiplied by one transition constant chosen before the form. -/
theorem exists_spin_jets_le_of_complex_jets (k : ℕ) (c b' d : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (N : SmoothRealOneForm (I := I) (M := M) → ℝ≥0∞) (C0 : ℝ) (hC0 : 0 < C0)
    (hN : ∀ α : SmoothRealOneForm (I := I) (M := M),
      orderedJetNorm k (chartCoordinatesLinear I c d χ (Q.fromRealForm α)) ≤
        ENNReal.ofReal C0 * N α) :
    ∃ D : ℝ, 0 < D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      orderedJetNorm k
          (chartZeroVector (MetricCovectorFrameCoordinates4.spinMetricCover C q hq) c b' χ hχb α) ≤
        ENNReal.ofReal D * N α := by
  obtain ⟨A, hA, hAc, hAeq⟩ := exists_chartZeroVector_transition Q
    (MetricCovectorFrameCoordinates4.spinMetricCover C q hq) c d b' χ hχc hχd hχb
  have hBc : HasCompactSupport (fun y => (A y).comp realPartCLM) :=
    hAc.comp_left (g := fun T : R4 →L[ℝ] R4 => T.comp realPartCLM)
      (ContinuousLinearMap.zero_comp _)
  obtain ⟨K, hK, hKb⟩ := exists_orderedJetNorm_clm_apply_le k (fun y => (A y).comp realPartCLM)
    (hA.clm_comp contDiff_const) hBc
  refine ⟨(K + 1) * C0, by positivity, fun α => ?_⟩
  rw [spin_chart_eq_comp C q hq Q c b' d χ hχb hχd A hAeq α]
  calc _ ≤ ENNReal.ofReal K * orderedJetNorm k
        (chartCoordinatesLinear I c d χ (Q.fromRealForm α)) :=
        hKb _ (chartCoordinates_contDiff I c d χ.contMDiff hχc hχd (Q.fromRealForm α))
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal C0 * N α) := mul_le_mul_right (hN α) _
    _ ≤ ENNReal.ofReal ((K + 1) * C0) * N α := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hK]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith)) _

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem four_copies (C N : ℝ≥0∞) : ∑ _r : Fin 4, C * N = 4 * C * N := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

omit [T2Space M] in
/-- The `Q`-frame complex chart jets of a real form are bounded by the scalar weak Sobolev norms
of the real parts of its components; the imaginary parts vanish. -/
theorem complex_jets_le_of_real_components (k : ℕ) (c d : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (N : SmoothRealOneForm (I := I) (M := M) → ℝ≥0∞) (C0 : ℝ)
    (hN : ∀ (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4),
      iteratedWeakSobolevNorm k 2
        (fun y => (chartCoordinatesLinear I c d χ (Q.fromRealForm α) y r).re) univ ≤
        ENNReal.ofReal C0 * N α)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    orderedJetNorm k (chartCoordinatesLinear I c d χ (Q.fromRealForm α)) ≤
      ENNReal.ofReal (4 * C0) * N α := by
  have hf := chartCoordinates_contDiff I c d χ.contMDiff hχc hχd (Q.fromRealForm α)
  have hcs := chartCoordinates_hasCompactSupport I c d hχc (Q.fromRealForm α)
  have him (r : Fin 4) :
      (fun y => (chartCoordinatesLinear I c d χ (Q.fromRealForm α) y r).im) =
        fun _ : EuStd => (0 : ℝ) :=
    funext (fun y => congrArg (fun v : R4 => v r) (chart_imag_part Q c d χ hχd α y))
  have h := orderedJetNorm_le_weakSobolev_components k hf hcs
  simp only [him, wkpNorm_zero_fun_zero (by norm_num : (1 : ℝ≥0∞) ≤ 2) isOpen_univ,
    Finset.sum_const_zero, add_zero] at h
  refine h.trans ((Finset.sum_le_sum fun r _ => hN α r).trans ?_)
  rw [four_copies, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

/-- **(8a).** The third spin-frame jets of a cut-off one-form are bounded by the literal `Q`-frame
H3 norm of `Q.fromRealForm α`, for an arbitrary defining finite partition of the H3 norm. -/
theorem exists_spin_chart_jets_le_H3
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c b' d : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ D : ℝ, 0 < D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      orderedJetNorm 3
          (chartZeroVector (MetricCovectorFrameCoordinates4.spinMetricCover C q hq) c b' χ hχb α) ≤
        ENNReal.ofReal D * ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
          (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm α)‖ := by
  have h := MetricCotangentFiniteRelocalizationH3.exists_actual_cutoff_H3_bound
    Q ρ a b ha hb c d χ.contMDiff hχc hχd
  exact exists_spin_jets_le_of_complex_jets C q hq Q 3 c b' d χ hχc hχb hχd
    (fun α => ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
      (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm α)‖)
    (4 * h.choose) (mul_pos (by norm_num) h.choose_spec.1)
    (complex_jets_le_of_real_components Q 3 c d χ hχc hχd _ h.choose
      (fun α r => (h.choose_spec.2 (Q.fromRealForm α) r).2))

/-- **(8c).** The fourth spin-frame jets of a cut-off one-form are bounded by the literal `Q`-frame
H4 norm of `Q.fromRealForm α`, for an arbitrary defining finite partition of the H4 norm. -/
theorem exists_spin_chart_jets_le_H4
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c b' d : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ D : ℝ, 0 < D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      orderedJetNorm 4
          (chartZeroVector (MetricCovectorFrameCoordinates4.spinMetricCover C q hq) c b' χ hχb α) ≤
        ENNReal.ofReal D * ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4
          (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm α)‖ := by
  have h := MetricCotangentOrderedRelocalization.exists_actual_cutoff_ordered_H4_bound
    Q ρ a b ha hb c d χ.contMDiff hχc hχd
  exact exists_spin_jets_le_of_complex_jets C q hq Q 4 c b' d χ hχc hχb hχd
    (fun α => ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4
      (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm α)‖)
    h.choose h.choose_spec.1 (fun α => (h.choose_spec.2 (Q.fromRealForm α)).1)

end Spin

end Frames

end IndexTheory.Index.CrossFrameJets
#lint- only unusedArguments simpNF checkType synTaut

import IndexTheory.Index.MetricCotangentOrderedRelocalization
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.SmoothOrderedWordLinear
open MetricComplexCotangent OrderedWordNorm MeasureTheory Set
open scoped ContDiff ENNReal
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Ordered differentiation is additive on actual smooth complex-vector functions. -/
theorem orderedPartial_add : ∀ k (α : Fin k → Fin d) {f g : E → C4},
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    orderedPartial k α (f+g) = orderedPartial k α f + orderedPartial k α g := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro α f g hf hg
    have hd : (fun x => fderiv ℝ (f+g) x (EuclideanSpace.single (α 0) 1)) =
        (fun x => fderiv ℝ f x (EuclideanSpace.single (α 0) 1)) +
        (fun x => fderiv ℝ g x (EuclideanSpace.single (α 0) 1)) := by
      funext x
      rw [fderiv_add (hf.differentiable (by simp)).differentiableAt
        (hg.differentiable (by simp)).differentiableAt]
      rfl
    change orderedPartial k _ _ = _
    rw [hd]
    exact ih _ ((hf.fderiv_right (by simp)).clm_apply contDiff_const)
      ((hg.fderiv_right (by simp)).clm_apply contDiff_const)

/-- Actual ordered differentiation commutes with a constant complex scalar. -/
theorem orderedPartial_smul : ∀ k (α : Fin k → Fin d) {f : E → C4},
    ContDiff ℝ ∞ f → ∀ z : ℂ,
    orderedPartial k α (z • f) = z • orderedPartial k α f := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro α f hf z
    have hd : (fun x => fderiv ℝ (z • f) x (EuclideanSpace.single (α 0) 1)) =
        z • (fun x => fderiv ℝ f x (EuclideanSpace.single (α 0) 1)) := by
      funext x
      rw [fderiv_const_smul (hf.differentiable (by simp)).differentiableAt z]
      rfl
    change orderedPartial k _ _ = _
    rw [hd]
    exact ih _ ((hf.fderiv_right (by simp)).clm_apply contDiff_const) z

private theorem snoc_tail {n : ℕ} (α : Fin (n+1) → Fin d) (i : Fin d) :
    (fun j : Fin (n+1) => Fin.snoc (α := fun _ => Fin d) α i j.succ) =
      Fin.snoc (α := fun _ => Fin d) (fun j : Fin n => α j.succ) i := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · simp only [Fin.snoc_castSucc]
    rw [← Fin.castSucc_succ, Fin.snoc_castSucc]

/-- Appending an index is exactly OUTER differentiation in the existing
inner-first word convention. No derivative permutation is used. -/
theorem orderedPartial_snoc : ∀ k (α : Fin k → Fin d) (i : Fin d) (f : E → C4),
    (fun x => fderiv ℝ (orderedPartial k α f) x (EuclideanSpace.single i 1)) =
      orderedPartial (k+1) (Fin.snoc (α := fun _ => Fin d) α i) f := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro α i f
    change (fun x => fderiv ℝ
      (orderedPartial k (fun j => α j.succ) (fun x => fderiv ℝ f x (EuclideanSpace.single (α 0) 1)))
      x (EuclideanSpace.single i 1)) = _
    rw [ih]
    change orderedPartial (k+1) (Fin.snoc (α := fun _ => Fin d) (fun j => α j.succ) i)
      (fun x => fderiv ℝ f x (EuclideanSpace.single (α 0) 1)) =
      orderedPartial (k+1) (fun j => Fin.snoc (α := fun _ => Fin d) α i j.succ)
      (fun x => fderiv ℝ f x (EuclideanSpace.single (Fin.snoc (α := fun _ => Fin d) α i 0) 1))
    rw [snoc_tail, Fin.snoc_apply_zero]

end IndexTheory.Index.SmoothOrderedWordLinear

namespace IndexTheory.Index.MetricCotangentCompletedWords
open Bundle Set Filter Function MeasureTheory Manifold
open MetricComplexCotangent HermitianSectionChartL2 HermitianSectionL2 OrderedWordNorm
open SmoothOrderedWordLinear MetricCotangentOrderedRelocalization
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

/-- The actual ordinary L2 class of a smooth cutoff word, complex linear in the
original smooth section. No weak derivative is selected in this definition. -/
def smoothWordL2 (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (k : ℕ) (α : Fin k → Fin (Module.finrank ℝ R4)) :
    SmoothL2 (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
      Lp C4 2 (volume : Measure E) where
  toFun s := (memLp_orderedPartial k α (chartCoordinates_contDiff I c d hχ hχc hχd (toSection I _ s))
    (chartCoordinates_hasCompactSupport I c d hχc (toSection I _ s))).toLp
      (orderedPartial k α (chartCoordinatesLinear I c d χ (toSection I _ s)))
  map_add' s t := by
    apply Lp.ext
    have hs := memLp_orderedPartial k α (chartCoordinates_contDiff I c d hχ hχc hχd (toSection I _ s))
      (chartCoordinates_hasCompactSupport I c d hχc (toSection I _ s))
    have ht := memLp_orderedPartial k α (chartCoordinates_contDiff I c d hχ hχc hχd (toSection I _ t))
      (chartCoordinates_hasCompactSupport I c d hχc (toSection I _ t))
    have hst := memLp_orderedPartial k α (chartCoordinates_contDiff I c d hχ hχc hχd (toSection I _ (s+t)))
      (chartCoordinates_hasCompactSupport I c d hχc (toSection I _ (s+t)))
    filter_upwards [hs.coeFn_toLp,ht.coeFn_toLp,hst.coeFn_toLp,Lp.coeFn_add (hs.toLp _) (ht.toLp _)]
      with y hsy hty hsty hsum
    rw [hsum,Pi.add_apply,hsy,hty,hsty]
    have he := congrArg (orderedPartial k α)
      ((chartCoordinatesLinear I c d χ).map_add (toSection I _ s) (toSection I _ t))
    exact congrFun (he.trans (orderedPartial_add k α
      (chartCoordinates_contDiff I c d hχ hχc hχd _) (chartCoordinates_contDiff I c d hχ hχc hχd _))) y
  map_smul' z s := by
    apply Lp.ext
    have hs := memLp_orderedPartial k α (chartCoordinates_contDiff I c d hχ hχc hχd (toSection I _ s))
      (chartCoordinates_hasCompactSupport I c d hχc (toSection I _ s))
    have hzs := memLp_orderedPartial k α (chartCoordinates_contDiff I c d hχ hχc hχd (toSection I _ (z • s)))
      (chartCoordinates_hasCompactSupport I c d hχc (toSection I _ (z • s)))
    filter_upwards [hs.coeFn_toLp,hzs.coeFn_toLp,Lp.coeFn_smul z (hs.toLp _)] with y hsy hzsy hsmul
    simp only [RingHom.id_apply]
    rw [hsmul,Pi.smul_apply,hsy,hzsy]
    have he := congrArg (orderedPartial k α)
      ((chartCoordinatesLinear I c d χ).map_smul z (toSection I _ s))
    exact congrFun (he.trans (orderedPartial_smul k α (chartCoordinates_contDiff I c d hχ hχc hχd _) z)) y

private theorem norm_toLp_bound {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → C4}
    (hf : MemLp f 2 volume) {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hb : eLpNorm f 2 volume ≤ ENNReal.ofReal C * ENNReal.ofReal N) :
    ‖hf.toLp f‖ ≤ C * N := by
  rw [Lp.norm_toLp]
  calc
    _ ≤ (ENNReal.ofReal C * ENNReal.ofReal N).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) hb
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hN]

private theorem dense_extend {S X Y : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup X] [Module ℂ X] [IsBoundedSMul ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (e : S →ₗ[ℂ] X) (f : S →ₗ[ℂ] Y) (hd : DenseRange e)
    {C : ℝ} (hb : ∀ s, ‖f s‖ ≤ C * ‖e s‖) :
    ∃! T : X →L[ℂ] Y, (∀ s, T (e s) = f s) ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  refine ⟨f.extendOfNorm e, ⟨?_, LinearMap.norm_extendOfNorm_apply_le hd C hb⟩, ?_⟩
  · exact fun s => LinearMap.extendOfNorm_eq hd ⟨C,hb⟩ s
  · intro T hT
    exact (LinearMap.extendOfNorm_unique hd C hb T (by ext s; exact hT.1 s)).symm

private theorem dense_function_eq {S X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (e : S → X) (hd : DenseRange e)
    (f g : X → Y) (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ s, f (e s) = g (e s)) : f = g := by
  funext x
  exact isClosed_property hd (isClosed_eq hf hg) hs x

variable {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance lowerH3Normed : NormedAddCommGroup
    (HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance lowerH3Inner : InnerProductSpace ℂ
    (HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH3.h3InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
private local instance lowerH3Space : NormedSpace ℂ
    (HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (lowerH3Inner Q ρ a b ha hb).toNormedSpace
private local instance h4Normed : NormedAddCommGroup
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  Submodule.normedAddCommGroup (HermitianSectionH4.h4Submodule
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
private local instance h4Seminormed : SeminormedAddCommGroup
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (h4Normed Q ρ a b ha hb).toSeminormedAddCommGroup
private local instance h4Metric : MetricSpace
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (h4Normed Q ρ a b ha hb).toMetricSpace

private local instance h4Space : NormedSpace ℂ
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH4.h4InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).toNormedSpace

set_option backward.isDefEq.respectTransparency false

/-- Uniform completed cutoff word maps on the literal original H4 carrier.
The bound is derived from actual finite coefficient relocalization. -/
theorem exists_uniform_cutoff_word_extensions (c d : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k ≤ 4 → ∀ α : Fin k → Fin (Module.finrank ℝ R4),
      ∃! T : HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb →L[ℂ]
          Lp C4 2 (volume : Measure E),
        (∀ s, T (HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber)
          I g ρ a b ha hb s) = smoothWordL2 Q c d hχ hχc hχd k α s) ∧ ∀ u, ‖T u‖ ≤ C * ‖u‖ := by
  have hnorm := exists_actual_cutoff_ordered_H4_bound Q ρ a b ha hb c d hχ hχc hχd
  let C := hnorm.choose
  have hC := hnorm.choose_spec.1
  have hbound := hnorm.choose_spec.2
  refine ⟨C,hC,?_⟩
  intro k hk α
  have hbb (s : SmoothL2 (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
      ‖smoothWordL2 Q c d hχ hχc hχd k α s‖ ≤ C *
        ‖HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ := by
    exact norm_toLp_bound ((hbound (toSection I _ s)).2 k hk α).1 hC.le
      (norm_nonneg _) ((hbound (toSection I _ s)).2 k hk α).2
  have hext := dense_extend (HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb) (smoothWordL2 Q c d hχ hχc hχd k α)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) hbb
  exact hext



variable (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (hχc : tsupport χ ⊆ (chartAt H c).source)
  (hχd : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)

/-- The bounded actual cutoff word on the unchanged minimal H4 carrier. -/
def cutoffWord (k : ℕ) (hk : k ≤ 4) (α : Fin k → Fin (Module.finrank ℝ R4)) :
    HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp C4 2 (volume : Measure E) :=
  ((exists_uniform_cutoff_word_extensions Q ρ a b ha hb c d hχ hχc hχd).choose_spec.2 k hk α).choose

/-- Exact agreement with the genuine ordinary smooth word class. -/
theorem cutoffWord_smooth (k : ℕ) (hk : k ≤ 4) (α : Fin k → Fin (Module.finrank ℝ R4))
    (s : SmoothL2 (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    cutoffWord Q ρ a b ha hb c d hχ hχc hχd k hk α
      (HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s) =
      smoothWordL2 Q c d hχ hχc hχd k α s := by
  have h := (exists_uniform_cutoff_word_extensions Q ρ a b ha hb c d hχ hχc hχd).choose_spec.2 k hk α
  exact h.choose_spec.1.1 s

/-- One positive constant controls every completed cutoff word through four. -/
theorem exists_uniform_cutoffWord_norm :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ hk : k ≤ 4, ∀ α : Fin k → Fin (Module.finrank ℝ R4),
      ∀ u, ‖cutoffWord Q ρ a b ha hb c d hχ hχc hχd k hk α u‖ ≤ C * ‖u‖ := by
  have h := exists_uniform_cutoff_word_extensions Q ρ a b ha hb c d hχ hχc hχd
  exact ⟨h.choose,h.choose_spec.1,fun k hk α => (h.choose_spec.2 k hk α).choose_spec.1.2⟩

/-- The value word is exactly the ORIGINAL chartL2 of the ORIGINAL L2 inclusion. -/
theorem cutoffWord_zero_chartL2 (α : Fin 0 → Fin (Module.finrank ℝ R4))
    (u : HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :
    cutoffWord Q ρ a b ha hb c d hχ hχc hχd 0 (by omega) α u =
      chartL2 I g c d hχ hχc hχd
        (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u) := by
  have hs (s : SmoothL2 (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
      cutoffWord Q ρ a b ha hb c d hχ hχc hχd 0 (by omega) α
        (HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s) =
      chartL2 I g c d hχ hχc hχd
        (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
          (HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s)) := by
    have hs0 := cutoffWord_smooth Q ρ a b ha hb c d hχ hχc hχd 0 (by omega) α s
    have hz : smoothWordL2 Q c d hχ hχc hχd 0 α s = smoothChartL2 I g c d hχ hχc hχd s := rfl
    have hi := congrArg (chartL2 I g c d hχ hχc hχd)
      (HermitianSectionH4.inclusion_smoothEmbedding (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s)
    exact hs0.trans (hz.trans ((hi.trans (chartL2_smoothEmbedding I g c d hχ hχc hχd s)).symm))
  have he := dense_function_eq
    (HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (cutoffWord Q ρ a b ha hb c d hχ hχc hχd 0 (by omega) α)
    (fun v => chartL2 I g c d hχ hχc hχd
      (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb v))
    (cutoffWord Q ρ a b ha hb c d hχ hχc hχd 0 (by omega) α).continuous
    ((chartL2 I g c d hχ hχc hχd).continuous.comp
      (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous) hs
  exact congrFun he u


/-- Equality of the actual ordinary L2 representatives, hence in particular AE
compatibility with the existing original chart map. -/
theorem cutoffWord_zero_ae_chartL2 (α : Fin 0 → Fin (Module.finrank ℝ R4))
    (u : HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :
    (cutoffWord Q ρ a b ha hb c d hχ hχc hχd 0 (by omega) α u : E → C4) =ᵐ[volume]
      (chartL2 I g c d hχ hχc hχd
        (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u) : E → C4) := by
  exact Eventually.of_forall (fun y => congrArg (fun z : Lp C4 2 (volume : Measure E) => z y)
    (cutoffWord_zero_chartL2 Q ρ a b ha hb c d hχ hχc hχd α u))


/-- Every completed adjacent word pair satisfies the genuine scalarized weak
partial identity. One original smooth H4 approximation supplies BOTH L2 limits;
the appended index is the outer derivative, with no word permutation. -/
theorem cutoffWord_hasWeakPartialDeriv (k : ℕ) (hk : k+1 ≤ 4)
    (α : Fin k → Fin (Module.finrank ℝ R4)) (i : Fin (Module.finrank ℝ R4))
    (u : HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :
    ∀ L : C4 →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => L (cutoffWord Q ρ a b ha hb c d hχ hχc hχd (k+1) hk (Fin.snoc α i) u y))
      (fun y => L (cutoffWord Q ρ a b ha hb c d hχ hχc hχd k (by omega) α u y)) univ := by
  have hseq := HermitianSectionH4.exists_smooth_sequence
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u
  let s := hseq.choose
  have hs : Tendsto (fun n => HermitianSectionH4.smoothEmbeddingH4
      (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr hseq.choose_spec
  let v : ℕ → E → C4 := fun n => orderedPartial k α
    (chartCoordinatesLinear I c d χ (toSection I _ (s n)))
  have hf (n) := chartCoordinates_contDiff I c d hχ hχc hχd (toSection I _ (s n))
  have hc (n) := chartCoordinates_hasCompactSupport I c d hχc (toSection I _ (s n))
  have hv (n) : MemLp (v n) 2 volume := memLp_orderedPartial k α (hf n) (hc n)
  have hd (n) : (fun y => fderiv ℝ (v n) y (EuclideanSpace.single i 1)) =
      orderedPartial (k+1) (Fin.snoc α i)
        (chartCoordinatesLinear I c d χ (toSection I _ (s n))) := orderedPartial_snoc k α i _
  have hdword (n) := memLp_orderedPartial (k+1) (Fin.snoc α i) (hf n) (hc n)
  have hdv (n) : MemLp (fun y => fderiv ℝ (v n) y (EuclideanSpace.single i 1)) 2 volume :=
    (congrArg (fun f : E → C4 => MemLp f 2 volume) (hd n)).mpr (hdword n)
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume i
    (fun n => (contDiff_orderedPartial k α (hf n)).of_le (by simp)) hv hdv
  · have ht := ((cutoffWord Q ρ a b ha hb c d hχ hχc hχd k (by omega) α).continuous.tendsto u).comp hs
    exact Tendsto.congr (fun n => cutoffWord_smooth Q ρ a b ha hb c d hχ hχc hχd k (by omega) α (s n)) ht
  · have ht := ((cutoffWord Q ρ a b ha hb c d hχ hχc hχd (k+1) hk (Fin.snoc α i)).continuous.tendsto u).comp hs
    exact Tendsto.congr (fun n =>
      (cutoffWord_smooth Q ρ a b ha hb c d hχ hχc hχd (k+1) hk (Fin.snoc α i) (s n)).trans
        ((hdword n).toLp_congr (hdv n) (Eventually.of_forall (fun y => congrFun (hd n).symm y)))) ht

/-- Smooth agreement determines the completed word map among ALL continuous
linear maps, without a separately supplied bound for the competing map. -/
theorem cutoffWord_unique (k : ℕ) (hk : k ≤ 4) (α : Fin k → Fin (Module.finrank ℝ R4))
    (T : HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp C4 2 (volume : Measure E))
    (hT : ∀ s, T (HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber)
      I g ρ a b ha hb s) = smoothWordL2 Q c d hχ hχc hχd k α s) :
    T = cutoffWord Q ρ a b ha hb c d hχ hχc hχd k hk α := by
  have he := dense_function_eq
    (HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    T (cutoffWord Q ρ a b ha hb c d hχ hχc hχd k hk α) T.continuous
    (cutoffWord Q ρ a b ha hb c d hχ hχc hχd k hk α).continuous
    (fun s => (hT s).trans (cutoffWord_smooth Q ρ a b ha hb c d hχ hχc hχd k hk α s).symm)
  exact ContinuousLinearMap.ext (congrFun he)

/-- ONE original smooth approximation recovers every completed cutoff word
through order four as an ordinary L2 limit. -/
theorem exists_original_smooth_word_approximation
    (u : HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :
    ∃ s : ℕ → SmoothL2 (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g),
      Tendsto (fun n => HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a b ha hb (s n)) atTop (𝓝 u) ∧
      ∀ k : ℕ, ∀ hk : k ≤ 4, ∀ α : Fin k → Fin (Module.finrank ℝ R4),
        Tendsto (fun n => smoothWordL2 Q c d hχ hχc hχd k α (s n)) atTop
          (𝓝 (cutoffWord Q ρ a b ha hb c d hχ hχc hχd k hk α u)) := by
  have hseq := HermitianSectionH4.exists_smooth_sequence
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u
  have hs : Tendsto (fun n => HermitianSectionH4.smoothEmbeddingH4
      (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (hseq.choose n)) atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr hseq.choose_spec
  refine ⟨hseq.choose,hs,?_⟩
  intro k hk α
  have ht := ((cutoffWord Q ρ a b ha hb c d hχ hχc hχd k hk α).continuous.tendsto u).comp hs
  exact Tendsto.congr (fun n => cutoffWord_smooth Q ρ a b ha hb c d hχ hχc hχd k hk α (hseq.choose n)) ht

end IndexTheory.Index.MetricCotangentCompletedWords
#lint- only unusedArguments simpNF synTaut

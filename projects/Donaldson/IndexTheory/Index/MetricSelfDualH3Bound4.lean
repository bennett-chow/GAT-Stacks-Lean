import IndexTheory.Index.MetricSelfDualSmoothProjection4
import IndexTheory.Index.MetricTwoFormH3WordReconstruction4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricSelfDualH3Bound4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 MetricSelfDualProjection4 MetricSelfDualSmoothProjection4
open HermitianSectionL2 HermitianSectionChartL2 OrderedWordNorm FiniteWordEmbeddings
open scoped Manifold ContDiff Topology ENNReal

private theorem orderedPartial_clm {d : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) :
    ∀ k (α : Fin k → Fin d) {f : EuclideanSpace ℝ (Fin d) → F},
      ContDiff ℝ ∞ f → orderedPartial k α (fun x => L (f x)) =
        fun x => L (orderedPartial k α f x) := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro α f hf
    change orderedPartial k (fun i => α i.succ)
      (fun x => fderiv ℝ (fun y => L (f y)) x (EuclideanSpace.single (α 0) 1)) = _
    have he : (fun x => fderiv ℝ (fun y => L (f y)) x (EuclideanSpace.single (α 0) 1)) =
        fun x => L (fderiv ℝ f x (EuclideanSpace.single (α 0) 1)) := by
      funext x
      exact congrArg (fun T => T (EuclideanSpace.single (α 0) 1))
        ((L.hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt).fderiv)
    rw [he]
    exact ih _ ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

private theorem clm_word_bound {d : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {k : ℕ} {N : ℝ} (hN : WordL2Bound k f N) :
    WordL2Bound k (fun x => L (f x)) (‖L‖ * N) := by
  intro r hr α
  rw [orderedPartial_clm L r α hf]
  have hm := memLp_orderedPartial r α hf hc
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (L.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => L.le_opNorm (orderedPartial r α f x)) 2
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.ne) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg L)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (hN r hr α) (norm_nonneg L))

private theorem toReal_le_of_norm_bound {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {μ : Measure X} {f : X → Y} (hf : MemLp f 2 μ)
    {N : ℝ} (h : ‖hf.toLp f‖ ≤ N) : (eLpNorm f 2 μ).toReal ≤ N := by
  simpa only [Lp.norm_toLp] using h

private theorem le_three_cases {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (h2 : P 2) (h3 : P 3) (k : ℕ) (hk : k ≤ 3) : P k := by
  interval_cases k <;> assumption

private theorem word_bound_of_eq {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    {f g : EuclideanSpace ℝ (Fin d) → F} {k : ℕ} {N : ℝ}
    (h : f = g) (hg : WordL2Bound k g N) : WordL2Bound k f N := h.symm ▸ hg

section GenericWords
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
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

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

omit [SecondCountableTopology F] in
private theorem defining_words_le_H3
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) : WordL2Bound 3
      (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s))
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V)
        I g ρ a b ha hb s‖ := by
  have hf := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ s)
  have hc := chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) (toSection I _ s)
  have h2 := WithLp.norm_fst_le _ (HermitianSectionH3.graphMap (F := F)
    (V := V) I g ρ a b ha hb s)
  have h1 := (WithLp.norm_fst_le _ (HermitianSectionH2.graphMap (F := F)
    (V := V) I g ρ a b ha hb s)).trans h2
  apply le_three_cases
  · intro α
    apply toReal_le_of_norm_bound (memLp_orderedPartial _ α hf hc)
    change ‖(HermitianSectionH1.graphMap (F := F) (V := V)
      I g ρ a b ha hb s).snd (j,none)‖ ≤ _
    exact (PiLp.norm_apply_le _ _).trans ((WithLp.norm_snd_le _ _).trans h1)
  · intro α
    apply toReal_le_of_norm_bound (memLp_orderedPartial _ α hf hc)
    change ‖(HermitianSectionH1.graphMap (F := F) (V := V)
      I g ρ a b ha hb s).snd (j,some (α 0))‖ ≤ _
    exact (PiLp.norm_apply_le _ _).trans ((WithLp.norm_snd_le _ _).trans h1)
  · intro α
    apply toReal_le_of_norm_bound (memLp_orderedPartial _ α hf hc)
    change ‖(HermitianSectionH2.graphMap (F := F) (V := V)
      I g ρ a b ha hb s).snd (j,α 0,α 1)‖ ≤ _
    exact (PiLp.norm_apply_le _ _).trans ((WithLp.norm_snd_le _ _).trans h2)
  · intro α
    apply toReal_le_of_norm_bound (memLp_orderedPartial _ α hf hc)
    change ‖(HermitianSectionH3.graphMap (F := F) (V := V)
      I g ρ a b ha hb s).snd (j,α 0,α 1,α 2)‖ ≤
      ‖HermitianSectionH3.graphMap (F := F) (V := V) I g ρ a b ha hb s‖
    exact (PiLp.norm_apply_le _ _).trans (WithLp.norm_snd_le _ _)

end GenericWords

local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : Spin4.SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- One bound on the actual smooth projection in the unchanged original H3
norm, obtained from the SAME defining words through order three. -/
theorem exists_smooth_projection_H3_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ContMDiffSection I C6 ∞ (complexCore C).Fiber,
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb (projectSection C s)‖ ≤
      K * ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb s‖ := by
  have hrecAll := MetricTwoFormH3WordReconstruction4.exists_H3_norm_le_defining_words
    C g ρ a b ha hb
  let A := hrecAll.choose
  have hA := hrecAll.choose_spec.1
  have hrec := hrecAll.choose_spec.2
  refine ⟨A*‖projection‖,mul_nonneg hA (norm_nonneg _),?_⟩
  intro s
  have hw (j : J) : WordL2Bound 3
      (chartCoordinatesLinear I (a j) (b j) (ρ j) (projectSection C s))
      (‖projection‖ * ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6)
        (V := (complexCore C).Fiber) I g ρ a b ha hb s‖) := by
    have hp := clm_word_bound projection
      (chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s)
      (chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) s)
      (defining_words_le_H3 I g ρ a b ha hb s j)
    exact word_bound_of_eq (projectSection_chart C (a j) (b j) (ρ j) (hb j) s) hp
  exact (hrec (projectSection C s) _ hw).trans_eq (mul_assoc _ _ _).symm
end IndexTheory.Index.MetricSelfDualH3Bound4
#lint- only unusedArguments simpNF synTaut

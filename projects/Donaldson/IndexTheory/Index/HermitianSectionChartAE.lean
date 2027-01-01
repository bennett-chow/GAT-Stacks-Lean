import IndexTheory.Index.HermitianSectionChartL2

/-!
Transport of almost-everywhere equality along the actual `toEuclidean` map.
The model Haar measure is the pinned basis-normalized measure; its pushforward
is Euclidean volume. No measurability of the compared functions is required.
-/

noncomputable section

namespace IndexTheory.Index.ChartModelMeasureTransport

open MeasureTheory Manifold Set
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem ae_eq_comp_toEuclidean {A : Type*} {f h : EuStd → A}
    (hfh : f =ᵐ[(volume : Measure EuStd)] h) :
    (fun z : E => f (toEuclidean z)) =ᵐ[modelHaar (E := E)]
      (fun z : E => h (toEuclidean z)) := by
  rw [← map_toEuclidean_modelHaar_eq_volume (E := E)] at hfh
  exact ae_of_ae_map (toEuclidean (E := E)).continuous.measurable.aemeasurable hfh

theorem ae_eq_comp_toEuclidean_restrict {A : Type*} {f h : EuStd → A}
    {S : Set EuStd} (hS : MeasurableSet S)
    (hfh : f =ᵐ[(volume : Measure EuStd).restrict S] h) :
    (fun z : E => f (toEuclidean z))
      =ᵐ[(modelHaar (E := E)).restrict (toEuclidean ⁻¹' S)]
        (fun z : E => h (toEuclidean z)) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' hS] at hfh
  rw [Filter.EventuallyEq,
    ae_restrict_iff' ((toEuclidean (E := E)).continuous.measurable hS)]
  rw [← map_toEuclidean_modelHaar_eq_volume (E := E)] at hfh
  exact ae_of_ae_map (toEuclidean (E := E)).continuous.measurable.aemeasurable hfh

end IndexTheory.Index.ChartModelMeasureTransport


/-!
Measurable zero extension and pointwise linearity for the existing Euclidean
chart push. No smoothness or support assumption is imposed on the input map.
-/

noncomputable section

namespace IndexTheory.Index.HermitianSectionChartL2

open Set MeasureTheory Manifold
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F]

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem pushed_measurable [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace F] (a : M) {u : M → F} (hu : Measurable u) :
    Measurable (pushed I a u) := by
  classical
  let S := chartTargetEuclid (I := I) (M := M) a
  let inv : EuStd → M := S.piecewise
    (fun y => (extChartAt I a).symm (toEuclidean.symm y)) (fun _ => a)
  have hS : MeasurableSet S := chartTargetEuclid_measurableSet a
  have hinv : Measurable inv :=
    (continuousOn_symm_toEuclideanSymm (I := I) a).measurable_piecewise
      continuousOn_const hS
  have heq : pushed I a u = S.indicator (u ∘ inv) := by
    funext y
    by_cases hy : y ∈ S
    · simp only [indicator_of_mem hy, Function.comp_apply, inv,
        piecewise_eq_of_mem S _ _ hy]
      exact pushed_apply_of_mem I a u hy
    · rw [indicator_of_notMem hy]
      exact pushed_apply_of_notMem I a u hy
  rw [heq]
  exact (hu.comp hinv).indicator hS

theorem pushed_zero (a : M) : pushed I a (0 : M → F) = 0 := by
  funext y
  simp [pushed]

theorem pushed_add (a : M) (u v : M → F) :
    pushed I a (u + v) = pushed I a u + pushed I a v := by
  funext y
  simp only [pushed, Pi.add_apply]
  split_ifs <;> simp

theorem pushed_smul {𝕜 : Type*} [SMulZeroClass 𝕜 F] (a : M) (c : 𝕜) (u : M → F) :
    pushed I a (c • u) = c • pushed I a u := by
  funext y
  simp only [pushed, Pi.smul_apply]
  split_ifs <;> simp

end IndexTheory.Index.HermitianSectionChartL2


noncomputable section
namespace IndexTheory.Index.HermitianSectionChartAE
open Bundle Filter Function MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [SecondCountableTopology F]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NormedSpace ℝ F] in
/-- The existing all-measurable scalar comparison bounds vector-valued
zero extensions with one constant on the fixed compact support. -/
theorem exists_pushed_eLpNorm_le_of_measurable
    (g : SmoothRiemannianMetric I M) (a : M) {K : Set M}
    (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : M → F, Measurable u → tsupport u ⊆ K →
      eLpNorm (pushed I a u) 2 volume ≤ ENNReal.ofReal B *
        eLpNorm u 2 (riemannianVolumeMeasure I M g) := by
  obtain ⟨B, hB, hb⟩ :=
    eLpNorm_chartPushedRaw_le_const_mul_eLpNorm_riemannianMeasure_uniform_of_subset
      (I := I) g a hK hKa (p := 2) (by norm_num) (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro u hu huK
  have hpu : AEStronglyMeasurable (pushed I a u) (volume : Measure EuStd) :=
    (pushed_measurable I a hu).aestronglyMeasurable
  have hus : tsupport (fun x => ‖u x‖) ⊆ K :=
    (tsupport_comp_subset (g := fun v : F => ‖v‖) (by simp) u).trans huK
  have hbound := hb hu.norm hus
  rw [← pushed_norm I a u] at hbound
  have hs : support (pushed I a u) ⊆ chartTargetEuclid (I := I) a := by
    intro y hy
    by_contra hn
    exact hy (pushed_apply_of_notMem I a u hn)
  rw [eLpNorm_norm _ hpu.restrict,
    eLpNorm_restrict_eq_of_support_subset hpu hs] at hbound
  rw [eLpNorm_norm _ hu.aestronglyMeasurable] at hbound
  exact hbound

/-- Uniform multiplication bound for the raw cutoff representative. -/
theorem exists_cutoff_eLpNorm_le (g : SmoothRiemannianMetric I M)
    {ρ : M → ℝ} (hρ : Continuous ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : M → F, Measurable f →
      eLpNorm (fun x => ρ x • f x) 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal B * eLpNorm f 2 (riemannianVolumeMeasure I M g) := by
  obtain ⟨B, hB⟩ := (HasCompactSupport.of_compactSpace ρ).exists_bound_of_continuous hρ
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro f hf
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hρ.measurable.smul hf).aestronglyMeasurable _ 2
  filter_upwards [] with x
  change ‖ρ x • f x‖ ≤ max B 1 * ‖f x‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left _ _)) (norm_nonneg _)

/-- One fixed constant bounds every measurable raw cutoff representative. -/
theorem exists_cutoffPushed_eLpNorm_le
    (g : SmoothRiemannianMetric I M) (a : M) {ρ : M → ℝ}
    (hρ : Continuous ρ) (hρa : tsupport ρ ⊆ (chartAt H a).source) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : M → F, Measurable f →
      eLpNorm (pushed I a (fun x => ρ x • f x)) 2 volume ≤
        ENNReal.ofReal B * eLpNorm f 2 (riemannianVolumeMeasure I M g) := by
  obtain ⟨D, hD, hd⟩ := exists_pushed_eLpNorm_le_of_measurable (F := F) I g a
    (isClosed_tsupport ρ).isCompact hρa
  obtain ⟨B, hB, hb⟩ := exists_cutoff_eLpNorm_le (F := F) I g hρ
  refine ⟨D * B, mul_pos hD hB, ?_⟩
  intro f hf
  have h := (hd (fun x => ρ x • f x) (hρ.measurable.smul hf)
    (tsupport_smul_subset_left _ _)).trans
    (mul_le_mul' le_rfl (hb f hf))
  simpa only [ENNReal.ofReal_mul hD.le, mul_assoc] using h

/-- The raw cutoff-pullback respects original-volume AE equality. Its proof
uses the zero case of the same all-measurable compact-support estimate. -/
theorem cutoffPushed_congr_ae
    (g : SmoothRiemannianMetric I M) (a : M) {ρ : M → ℝ}
    (hρ : Continuous ρ) (hρa : tsupport ρ ⊆ (chartAt H a).source)
    {f h : M → F} (hf : Measurable f) (hh : Measurable h)
    (heq : f =ᵐ[riemannianVolumeMeasure I M g] h) :
    pushed I a (fun x => ρ x • f x) =ᵐ[(volume : Measure EuStd)]
      pushed I a (fun x => ρ x • h x) := by
  obtain ⟨B, _, hb⟩ := exists_cutoffPushed_eLpNorm_le (F := F) I g a hρ hρa
  have hz : eLpNorm (fun x => f x - h x) 2 (riemannianVolumeMeasure I M g) = 0 := by
    apply (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
    filter_upwards [heq] with x hx
    simp only [hx, sub_self, Pi.zero_apply]
  have hbound := hb (fun x => f x - h x) (hf.sub hh)
  rw [hz, mul_zero] at hbound
  have hp := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp
    (le_antisymm hbound bot_le)
  filter_upwards [hp] with y hy
  by_cases hyt : y ∈ chartTargetEuclid (I := I) a
  · simp only [pushed, ite_eq_left hyt, smul_sub, Pi.zero_apply] at hy ⊢
    exact sub_eq_zero.mp hy
  · simp only [pushed, ite_eq_right hyt]

/-- The raw representative, not an arbitrary choice of an Lp representative
of a multiplier, has actual compact cutoff support and belongs to L2. -/
theorem cutoffPushed_memLp
    (g : SmoothRiemannianMetric I M) (a : M) {ρ : M → ℝ}
    (hρ : Continuous ρ) (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (f : Lp F 2 (riemannianVolumeMeasure I M g)) :
    MemLp (pushed I a (fun x => ρ x • f x)) 2 (volume : Measure EuStd) := by
  obtain ⟨B, _, hb⟩ := exists_cutoffPushed_eLpNorm_le (F := F) I g a hρ hρa
  exact lt_of_le_of_lt (hb f (Lp.stronglyMeasurable f).measurable)
    (ENNReal.mul_lt_top (by simp) (Lp.memLp f).eLpNorm_lt_top)

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- Raw cutoff-pullback as a complex-linear map on the existing ordinary Lp
carrier. The chosen representatives are compared only almost everywhere. -/
def cutoffPullbackLinear
    (g : SmoothRiemannianMetric I M) (a : M) {ρ : M → ℝ}
    (hρ : Continuous ρ) (hρa : tsupport ρ ⊆ (chartAt H a).source) :
    Lp F 2 (riemannianVolumeMeasure I M g) →ₗ[ℂ] Lp F 2 (volume : Measure EuStd) where
  toFun f := (cutoffPushed_memLp I g a hρ hρa f).toLp _
  map_add' f h := by
    apply Lp.ext
    have heq := cutoffPushed_congr_ae I g a hρ hρa
      (Lp.stronglyMeasurable (f + h)).measurable
      ((Lp.stronglyMeasurable f).measurable.add (Lp.stronglyMeasurable h).measurable)
      (Lp.coeFn_add f h)
    filter_upwards [(cutoffPushed_memLp I g a hρ hρa (f + h)).coeFn_toLp,
      (cutoffPushed_memLp I g a hρ hρa f).coeFn_toLp,
      (cutoffPushed_memLp I g a hρ hρa h).coeFn_toLp,
      Lp.coeFn_add ((cutoffPushed_memLp I g a hρ hρa f).toLp _)
        ((cutoffPushed_memLp I g a hρ hρa h).toLp _), heq] with y hsum hf hh hadd he
    rw [hadd, Pi.add_apply, hsum, hf, hh, he]
    simp only [pushed]
    split_ifs <;> simp [smul_add]
  map_smul' z f := by
    apply Lp.ext
    have heq := cutoffPushed_congr_ae I g a hρ hρa
      (Lp.stronglyMeasurable (z • f)).measurable
      (measurable_const.smul (Lp.stronglyMeasurable f).measurable)
      (Lp.coeFn_smul z f)
    filter_upwards [(cutoffPushed_memLp I g a hρ hρa (z • f)).coeFn_toLp,
      (cutoffPushed_memLp I g a hρ hρa f).coeFn_toLp,
      Lp.coeFn_smul z ((cutoffPushed_memLp I g a hρ hρa f).toLp _), heq]
      with y hzf hf hz he
    simp only [RingHom.id_apply]
    rw [hz, Pi.smul_apply, hzf, hf, he]
    simp only [pushed]
    split_ifs
    · exact smul_comm _ _ _
    · exact (smul_zero z).symm

theorem cutoffPullbackLinear_ae
    (g : SmoothRiemannianMetric I M) (a : M) {ρ : M → ℝ}
    (hρ : Continuous ρ) (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (f : Lp F 2 (riemannianVolumeMeasure I M g)) :
    cutoffPullbackLinear I g a hρ hρa f =ᵐ[(volume : Measure EuStd)]
      pushed I a (fun x => ρ x • f x) :=
  (cutoffPushed_memLp I g a hρ hρa f).coeFn_toLp

/-- A single bound is established before every Lp input. -/
theorem exists_cutoffPullbackLinear_norm_le
    (g : SmoothRiemannianMetric I M) (a : M) {ρ : M → ℝ}
    (hρ : Continuous ρ) (hρa : tsupport ρ ⊆ (chartAt H a).source) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : Lp F 2 (riemannianVolumeMeasure I M g),
      ‖cutoffPullbackLinear I g a hρ hρa f‖ ≤ B * ‖f‖ := by
  obtain ⟨B, hB, hb⟩ := exists_cutoffPushed_eLpNorm_le (F := F) I g a hρ hρa
  refine ⟨B, hB, ?_⟩
  intro f
  change ‖(cutoffPushed_memLp I g a hρ hρa f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (Lp.memLp f).ne)
    (hb f (Lp.stronglyMeasurable f).measurable)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB.le] using ht

/-- The actual bounded cutoff inverse-chart map on ordinary original-measure
Lp, with target the existing EuStd/volume Lp carrier. -/
def cutoffPullback
    (g : SmoothRiemannianMetric I M) (a : M) {ρ : M → ℝ}
    (hρ : Continuous ρ) (hρa : tsupport ρ ⊆ (chartAt H a).source) :
    Lp F 2 (riemannianVolumeMeasure I M g) →L[ℂ] Lp F 2 (volume : Measure EuStd) :=
  (cutoffPullbackLinear I g a hρ hρa).mkContinuous
    (Classical.choose (exists_cutoffPullbackLinear_norm_le (F := F) I g a hρ hρa))
    (Classical.choose_spec (exists_cutoffPullbackLinear_norm_le (F := F) I g a hρ hρa)).2

theorem cutoffPullback_ae
    (g : SmoothRiemannianMetric I M) (a : M) {ρ : M → ℝ}
    (hρ : Continuous ρ) (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (f : Lp F 2 (riemannianVolumeMeasure I M g)) :
    cutoffPullback I g a hρ hρa f =ᵐ[(volume : Measure EuStd)]
      pushed I a (fun x => ρ x • f x) :=
  cutoffPullbackLinear_ae I g a hρ hρa f

end IndexTheory.Index.HermitianSectionChartAE

namespace IndexTheory.Index.HermitianSectionChartAE
open Bundle Filter MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [SecondCountableTopology F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The two bounded maps agree on the original dense smooth-section domain,
hence on the SAME global L2 completion. No pointwise global section is chosen. -/
theorem chartL2_eq_cutoffPullback_localL2
    (g : SmoothRiemannianMetric I M) (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    chartL2 I g a b hρ hρa hρb u =
      cutoffPullback I g a hρ.continuous hρa
        (localL2 I (riemannianVolumeMeasure I M g) b u) := by
  let μ := riemannianVolumeMeasure I M g
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_eq (chartL2 I g a b hρ hρa hρb).continuous
      ((cutoffPullback I g a hρ.continuous hρa).continuous.comp (localL2 I μ b).continuous))
  intro s
  simp only [Function.comp_apply]
  rw [chartL2_smoothEmbedding, localL2_smoothEmbedding]
  apply Lp.ext
  have hleft : (smoothChartL2 I g a b hρ hρa hρb s : EuStd → F) =ᵐ[volume]
      pushed I a (fun x => ρ x • coordinates I μ b s x) :=
    (chartCoordinates_memLp I a b hρ hρa hρb (toSection I μ s)).coeFn_toLp
  have hcoord : (smoothCoordinates I μ b s : M → F) =ᵐ[μ] coordinates I μ b s :=
    (coordinates_memLp I μ b s).coeFn_toLp
  have heq := cutoffPushed_congr_ae I g a hρ.continuous hρa
    (Lp.stronglyMeasurable (smoothCoordinates I μ b s)).measurable
    (coordinates_measurable I μ b s) hcoord
  exact hleft.trans (heq.symm.trans
    (cutoffPullback_ae I g a hρ.continuous hρa (smoothCoordinates I μ b s)).symm)

/-- Equality of the actual existing bounded coordinate maps. -/
theorem chartL2_eq_cutoffPullback_comp
    (g : SmoothRiemannianMetric I M) (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) :
    chartL2 I g a b hρ hρa hρb =
      (cutoffPullback I g a hρ.continuous hρa).comp
        (localL2 (V := V) I (riemannianVolumeMeasure I M g) b) := by
  apply ContinuousLinearMap.ext
  intro u
  exact chartL2_eq_cutoffPullback_localL2 I g a b hρ hρa hρb u

/-- Exact raw cutoff inverse-chart representative of the EXISTING chartL2
map, for every original completed section and independent chart centers. -/
theorem chartL2_ae
    (g : SmoothRiemannianMetric I M) (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    chartL2 I g a b hρ hρa hρb u =ᵐ[(volume : Measure EuStd)]
      pushed I a (fun x => ρ x • localL2 I (riemannianVolumeMeasure I M g) b u x) := by
  rw [chartL2_eq_cutoffPullback_localL2 I g a b hρ hρa hρb u]
  exact cutoffPullback_ae I g a hρ.continuous hρa _

/-- The actual model-Haar version used by the weighted chart equations.
The chosen continuous-linear `toEuclidean` map is retained explicitly. -/
theorem chartL2_model_ae
    (g : SmoothRiemannianMetric I M) (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    (fun z => chartL2 I g a b hρ hρa hρb u (toEuclidean z))
      =ᵐ[(modelHaar (E := E)).restrict (extChartAt I a).target]
        (fun z => ρ ((extChartAt I a).symm z) •
          localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm z)) := by
  have h := ChartModelMeasureTransport.ae_eq_comp_toEuclidean
    (chartL2_ae I g a b hρ hρa hρb u)
  filter_upwards [ae_restrict_of_ae h,
    ae_restrict_mem (measurableSet_extChartAt_target (I := I) a)] with z hz hzt
  rw [hz, pushed_apply_of_mem I a _ ⟨z, hzt, rfl⟩,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The completed coordinate class has the same fixed compact AE support as
its raw cutoff representative; no support assertion is made pointwise. -/
theorem chartL2_ae_zero_off_cutoff_image
    (g : SmoothRiemannianMetric I M) (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ∀ᵐ y ∂(volume : Measure EuStd),
      y ∉ (fun x => toEuclidean (extChartAt I a x)) '' tsupport ρ →
        chartL2 I g a b hρ hρa hρb u y = 0 := by
  filter_upwards [chartL2_ae I g a b hρ hρa hρb u] with y hy
  intro hn
  rw [hy]
  apply Function.notMem_support.mp
  exact fun hs => hn (pushed_support_subset I a (tsupport_smul_subset_left _ _) hs)

end IndexTheory.Index.HermitianSectionChartAE

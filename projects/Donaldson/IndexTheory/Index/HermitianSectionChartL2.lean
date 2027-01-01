import IndexTheory.Index.HermitianSectionLocalL2
import DifferentialGeometry.Analysis.Sobolev.Manifold.Measure.UniformChartComparison

/-!
# Actual cutoff Euclidean L2 coordinates of Hermitian sections

A fixed smooth cutoff is supported inside an actual base chart and an actual
unitary bundle chart. The original smooth-section coordinates are complex
linear, globally smooth after zero extension, and have actual L2 first
derivatives. The pinned PC/GC compact-support measure comparison produces one
uniform bound for all sections. This extends the actual coordinate map to the
SAME original L2 completion without an onto measurable-section theorem.

This module does not construct H1, prove derivative closability or Rellich,
or assert a weak elliptic gain or Fredholmness.
-/

noncomputable section
namespace IndexTheory.Index.HermitianSectionChartL2
open Bundle Filter Function MeasureTheory Set
open IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F]

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Actual chart pullback, extended by zero off its actual target. -/
def pushed (a : M) (u : M → F) : EuStd → F := by
  classical
  exact fun y => if y ∈ chartTargetEuclid (I := I) a then
    u ((extChartAt I a).symm (toEuclidean.symm y)) else 0

theorem pushed_apply_of_mem (a : M) (u : M → F) {y : EuStd}
    (hy : y ∈ chartTargetEuclid (I := I) a) :
    pushed I a u y = u ((extChartAt I a).symm (toEuclidean.symm y)) := by
  simp [pushed, hy]

theorem pushed_apply_of_notMem (a : M) (u : M → F) {y : EuStd}
    (hy : y ∉ chartTargetEuclid (I := I) a) : pushed I a u y = 0 := by
  simp [pushed, hy]

theorem pushed_norm (a : M) (u : M → F) :
    (fun y => ‖pushed I a u y‖) = chartPushedRaw I a (fun x => ‖u x‖) := by
  ext y
  simp only [pushed, chartPushedRaw]
  split_ifs <;> simp

theorem pushed_support_subset (a : M) {u : M → F} {K : Set M}
    (hu : tsupport u ⊆ K) :
    support (pushed I a u) ⊆ (fun x => toEuclidean (extChartAt I a x)) '' K := by
  intro y hy
  have hyt : y ∈ chartTargetEuclid (I := I) a := by
    by_contra hn
    exact hy (pushed_apply_of_notMem I a u hn)
  have htarget : toEuclidean.symm y ∈ (extChartAt I a).target := by
    obtain ⟨z, hz, hzy⟩ := hyt
    simpa only [← hzy, ContinuousLinearEquiv.symm_apply_apply] using hz
  refine ⟨(extChartAt I a).symm (toEuclidean.symm y), ?_, ?_⟩
  · apply hu
    apply subset_tsupport
    simpa only [mem_support, pushed_apply_of_mem I a u hyt] using hy
  · change toEuclidean ((extChartAt I a) ((extChartAt I a).symm (toEuclidean.symm y))) = y
    rw [(extChartAt I a).right_inv htarget, ContinuousLinearEquiv.apply_symm_apply]

theorem pushed_tsupport_subset (a : M) {u : M → F} {K : Set M}
    (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source) (hu : tsupport u ⊆ K) :
    tsupport (pushed I a u) ⊆ (fun x => toEuclidean (extChartAt I a x)) '' K := by
  have hc := (image_extChartAt_compact_subset_target_of_subset (I := I) hK hKa).1
  have hci : IsCompact ((fun x => toEuclidean (extChartAt I a x)) '' K) := by
    simpa only [Set.image_image] using hc.image toEuclidean.continuous
  exact closure_minimal (pushed_support_subset I a hu) hci.isClosed

theorem pushed_hasCompactSupport (a : M) {u : M → F} {K : Set M}
    (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source) (hu : tsupport u ⊆ K) :
    HasCompactSupport (pushed I a u) := by
  have hc := (image_extChartAt_compact_subset_target_of_subset (I := I) hK hKa).1
  have hci : IsCompact ((fun x => toEuclidean (extChartAt I a x)) '' K) := by
    simpa only [Set.image_image] using hc.image toEuclidean.continuous
  exact hci.of_isClosed_subset (isClosed_tsupport _) (pushed_tsupport_subset I a hK hKa hu)

variable [NormedSpace ℝ F]

theorem contDiff_pushed [IsManifold I ∞ M] [I.Boundaryless]
    (a : M) {u : M → F} {K : Set M} (hK : IsCompact K)
    (hKa : K ⊆ (chartAt H a).source) (huK : tsupport u ⊆ K)
    (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) : ContDiff ℝ ∞ (pushed I a u) := by
  apply contMDiff_iff_contDiff.mp
  apply contMDiff_of_tsupport
  intro y hy
  obtain ⟨x, hx, rfl⟩ := pushed_tsupport_subset I a hK hKa huK hy
  have hxs : x ∈ (extChartAt I a).source := by
    simpa only [extChartAt_source] using hKa hx
  have hyt : toEuclidean (extChartAt I a x) ∈ chartTargetEuclid (I := I) a :=
    ⟨extChartAt I a x, (extChartAt I a).map_source hxs, rfl⟩
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I a).symm (extChartAt I a x) :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds ((extChartAt I a).map_source hxs))
  have hbase : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u ∘ (extChartAt I a).symm)
      (toEuclidean.symm (toEuclidean (extChartAt I a x))) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hu.contMDiffAt.comp _ hsymm
  have hcomp := hbase.comp (toEuclidean (extChartAt I a x))
    toEuclidean.symm.contDiff.contMDiff.contMDiffAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(chartTargetEuclid_isOpen (I := I) a).mem_nhds hyt] with z hz
  exact pushed_apply_of_mem I a u hz


theorem pushed_memLp [IsManifold I ∞ M] [I.Boundaryless]
    (a : M) {u : M → F} {K : Set M} (hK : IsCompact K)
    (hKa : K ⊆ (chartAt H a).source) (huK : tsupport u ⊆ K)
    (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) : MemLp (pushed I a u) 2 volume :=
  (contDiff_pushed I a hK hKa huK hu).continuous.memLp_of_hasCompactSupport
    (pushed_hasCompactSupport I a hK hKa huK)

theorem pushed_fderiv_apply_memLp [IsManifold I ∞ M] [I.Boundaryless]
    (a : M) {u : M → F} {K : Set M} (hK : IsCompact K)
    (hKa : K ⊆ (chartAt H a).source) (huK : tsupport u ⊆ K)
    (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) (v : EuStd) :
    MemLp (fun y => fderiv ℝ (pushed I a u) y v) 2 volume := by
  have hc := (contDiff_pushed I a hK hKa huK hu).continuous_fderiv (by simp)
  exact (hc.clm_apply continuous_const).memLp_of_hasCompactSupport
    ((pushed_hasCompactSupport I a hK hKa huK).fderiv_apply ℝ v)


section Measure
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The pinned scalar density comparison also bounds actual vector-valued
chart coordinates, with ONE constant valid for all supported smooth maps. -/
theorem exists_pushed_eLpNorm_le [SecondCountableTopology F] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (a : M) {K : Set M}
    (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → F),
      ContMDiff I 𝓘(ℝ, F) ∞ u → tsupport u ⊆ K →
      eLpNorm (pushed I a u) 2 volume ≤ ENNReal.ofReal C *
        eLpNorm u 2 (riemannianVolumeMeasure I M g) := by
  obtain ⟨C, hC, hb⟩ :=
    eLpNorm_chartPushedRaw_le_const_mul_eLpNorm_riemannianMeasure_uniform_of_subset
      (I := I) g a hK hKa (p := 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro u hu huK
  have hpm := (pushed_memLp I a hK hKa huK hu).aestronglyMeasurable
  have hus : tsupport (fun x => ‖u x‖) ⊆ K :=
    (tsupport_comp_subset (g := fun v : F => ‖v‖) (by simp) u).trans huK
  have hbound := hb hu.continuous.norm.measurable hus
  rw [← pushed_norm I a u] at hbound
  have hs : support (pushed I a u) ⊆ chartTargetEuclid (I := I) a := by
    intro y hy
    by_contra hn
    exact hy (pushed_apply_of_notMem I a u hn)
  rw [eLpNorm_norm _ hpm.restrict,
    eLpNorm_restrict_eq_of_support_subset hpm hs] at hbound
  rw [eLpNorm_norm _ hu.continuous.aestronglyMeasurable] at hbound
  exact hbound

end Measure

section Bundle
variable [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]

/-- Cut off an actual chart of an original smooth section. -/
def cutoffCoordinates (b : M) (ρ : M → ℝ) (s : ContMDiffSection I F ∞ V) : M → F :=
  fun x => ρ x • (trivializationAt F V b).linearMapAt ℂ x (s x)

omit [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] in
theorem cutoffCoordinates_tsupport (b : M) (ρ : M → ℝ) (s : ContMDiffSection I F ∞ V) :
    tsupport (cutoffCoordinates I b ρ s) ⊆ tsupport ρ :=
  tsupport_smul_subset_left _ _

def cutoffCoordinatesLinear (b : M) (ρ : M → ℝ) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] (M → F) where
  toFun := cutoffCoordinates I b ρ
  map_add' s t := by
    ext x
    simp [cutoffCoordinates, map_add, smul_add]
  map_smul' z s := by
    ext x
    change ρ x • (trivializationAt F V b).linearMapAt ℂ x (z • s x) =
      z • (ρ x • (trivializationAt F V b).linearMapAt ℂ x (s x))
    rw [map_smul]
    exact smul_comm _ _ _

omit [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ F] in
theorem contMDiff_cutoffCoordinates [ContMDiffVectorBundle ∞ F V I]
    (b : M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) :
    ContMDiff I 𝓘(ℝ, F) ∞ (cutoffCoordinates I b ρ s) := by
  apply contMDiff_of_tsupport
  intro x hx
  have hxb := hρb (cutoffCoordinates_tsupport I b ρ s hx)
  have hs := ((trivializationAt F V b).contMDiffAt_section_iff hxb).mp s.contMDiff.contMDiffAt
  apply (hρ.contMDiffAt.smul hs).congr_of_eventuallyEq
  filter_upwards [(trivializationAt F V b).open_baseSet.mem_nhds hxb] with y hy
  simp only [cutoffCoordinates, (trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hy]
  rfl


/-- Original smooth sections, cut off and pushed through the actual base chart. -/
def chartCoordinatesLinear (a b : M) (ρ : M → ℝ) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] (EuStd → F) where
  toFun s := pushed I a (cutoffCoordinates I b ρ s)
  map_add' s t := by
    ext y
    change pushed I a (cutoffCoordinates I b ρ (s + t)) y =
      pushed I a (cutoffCoordinates I b ρ s) y + pushed I a (cutoffCoordinates I b ρ t) y
    simp only [pushed]
    split_ifs
    · exact congrFun ((cutoffCoordinatesLinear I b ρ).map_add s t) _
    · simp
  map_smul' z s := by
    ext y
    change pushed I a (cutoffCoordinates I b ρ (z • s)) y =
      z • pushed I a (cutoffCoordinates I b ρ s) y
    simp only [pushed]
    split_ifs
    · exact congrFun ((cutoffCoordinatesLinear I b ρ).map_smul z s) _
    · simp

section Analytic
variable [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M] [HermitianSectionL2.UnitaryAtlas F V]
  [SecondCountableTopology F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [HermitianSectionL2.UnitaryAtlas F V] [SecondCountableTopology F] in
theorem chartCoordinates_contDiff (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) :
    ContDiff ℝ ∞ (chartCoordinatesLinear I a b ρ s) :=
  contDiff_pushed I a (isClosed_tsupport ρ).isCompact hρa
    (cutoffCoordinates_tsupport I b ρ s) (contMDiff_cutoffCoordinates I b hρ hρb s)

omit [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [HermitianSectionL2.UnitaryAtlas F V] [SecondCountableTopology F] in
theorem chartCoordinates_hasCompactSupport (a b : M) {ρ : M → ℝ}
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (s : ContMDiffSection I F ∞ V) :
    HasCompactSupport (chartCoordinatesLinear I a b ρ s) :=
  pushed_hasCompactSupport I a (isClosed_tsupport ρ).isCompact hρa
    (cutoffCoordinates_tsupport I b ρ s)

omit [T2Space M] [HermitianSectionL2.UnitaryAtlas F V] [SecondCountableTopology F] in
theorem chartCoordinates_memLp (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) :
    MemLp (chartCoordinatesLinear I a b ρ s) 2 volume :=
  (chartCoordinates_contDiff I a b hρ hρa hρb s).continuous.memLp_of_hasCompactSupport
    (chartCoordinates_hasCompactSupport I a b hρa s)

omit [T2Space M] [HermitianSectionL2.UnitaryAtlas F V] [SecondCountableTopology F] in
theorem chartCoordinates_fderiv_memLp (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v : EuStd) :
    MemLp (fun y => fderiv ℝ (chartCoordinatesLinear I a b ρ s) y v) 2 volume :=
  pushed_fderiv_apply_memLp I a (isClosed_tsupport ρ).isCompact hρa
    (cutoffCoordinates_tsupport I b ρ s) (contMDiff_cutoffCoordinates I b hρ hρb s) v

open HermitianSectionL2 HermitianSectionLocalL2 in
omit [FiniteDimensional ℝ E] [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SecondCountableTopology F] in
theorem smoothL2_norm_eq_eLpNorm_norm
    (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (s : SmoothL2 (F := F) (V := V) I μ) :
    ‖s‖ = (eLpNorm (fun x => ‖toSection I μ s x‖) 2 μ).toReal := by
  have hmem : MemLp (fun x => ‖toSection I μ s x‖) 2 μ :=
    (continuous_norm_section (toSection I μ s).contMDiff.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (sq_eq_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).mp
  have hsq := norm_smoothEmbedding_sq I μ s
  rw [(smoothEmbedding I μ).norm_map] at hsq
  rw [hsq, ← Lp.norm_toLp _ hmem, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hmem.coeFn_toLp] with x hx
  simp only [hx, real_inner_self_eq_norm_sq, norm_norm]


private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

open HermitianSectionL2 HermitianSectionLocalL2 in
theorem exists_chartCoordinates_norm_le (g : SmoothRiemannianMetric I M)
    (a b : M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)),
      ‖(chartCoordinates_memLp I a b hρ hρa hρb (toSection I _ s)).toLp
        (chartCoordinatesLinear I a b ρ (toSection I _ s))‖ ≤ C * ‖s‖ := by
  obtain ⟨D, hD, hDbound⟩ := exists_pushed_eLpNorm_le (F := F) I g a
    (isClosed_tsupport ρ).isCompact hρa
  obtain ⟨B, hB⟩ := (HasCompactSupport.of_compactSpace ρ).exists_bound_of_continuous hρ.continuous
  have hBpos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨D * max B 1, mul_pos hD hBpos, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  have hs := contMDiff_cutoffCoordinates I b hρ hρb (toSection I μ s)
  have hmem : MemLp (fun x => ‖toSection I μ s x‖) 2 μ :=
    (continuous_norm_section (toSection I μ s).contMDiff.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcut : eLpNorm (cutoffCoordinates I b ρ (toSection I μ s)) 2 μ ≤
      ENNReal.ofReal (max B 1) * eLpNorm (fun x => ‖toSection I μ s x‖) 2 μ := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hs.continuous.aestronglyMeasurable _ 2
    filter_upwards [] with x
    change ‖ρ x • (trivializationAt F V b).linearMapAt ℂ x (toSection I μ s x)‖ ≤ _
    rw [norm_smul, norm_norm]
    exact mul_le_mul ((hB x).trans (le_max_left _ _))
      (coordinates_norm_le I μ b s x) (norm_nonneg _) hBpos.le
  have he := (hDbound _ hs (cutoffCoordinates_tsupport I b ρ (toSection I μ s))).trans
    (mul_le_mul' le_rfl hcut)
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) hmem.ne)) he
  rw [Lp.norm_toLp]
  rw [smoothL2_norm_eq_eLpNorm_norm I μ s]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
    ENNReal.toReal_ofReal hBpos.le, mul_assoc, chartCoordinatesLinear, LinearMap.coe_mk, AddHom.coe_mk, μ] using ht



open HermitianSectionL2 in
def smoothChartL2 (g : SmoothRiemannianMetric I M)
    (a b : M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) :
    SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ] Lp F 2 (volume : Measure EuStd) where
  toFun s := (chartCoordinates_memLp I a b hρ hρa hρb (toSection I _ s)).toLp
    (chartCoordinatesLinear I a b ρ (toSection I _ s))
  map_add' s t := by
    apply Lp.ext
    filter_upwards [(chartCoordinates_memLp I a b hρ hρa hρb (toSection I _ (s + t))).coeFn_toLp,
      (chartCoordinates_memLp I a b hρ hρa hρb (toSection I _ s)).coeFn_toLp,
      (chartCoordinates_memLp I a b hρ hρa hρb (toSection I _ t)).coeFn_toLp,
      Lp.coeFn_add
        ((chartCoordinates_memLp I a b hρ hρa hρb (toSection I _ s)).toLp _)
        ((chartCoordinates_memLp I a b hρ hρa hρb (toSection I _ t)).toLp _)]
      with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((chartCoordinatesLinear I a b ρ).map_add (toSection I _ s) (toSection I _ t)) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(chartCoordinates_memLp I a b hρ hρa hρb (toSection I _ (z • s))).coeFn_toLp,
      (chartCoordinates_memLp I a b hρ hρa hρb (toSection I _ s)).coeFn_toLp,
      Lp.coeFn_smul z ((chartCoordinates_memLp I a b hρ hρa hρb (toSection I _ s)).toLp _)]
      with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((chartCoordinatesLinear I a b ρ).map_smul z (toSection I _ s)) y

open HermitianSectionL2 in
/-- Boundedness is derived from actual compact-support density comparison;
no section-dependent norm-ratio estimate is used. -/
def smoothChartL2CLM (g : SmoothRiemannianMetric I M)
    (a b : M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) :
    SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →L[ℂ] Lp F 2 (volume : Measure EuStd) :=
  (smoothChartL2 I g a b hρ hρa hρb).mkContinuous
    (Classical.choose (exists_chartCoordinates_norm_le I g a b hρ hρa hρb))
    (Classical.choose_spec (exists_chartCoordinates_norm_le I g a b hρ hρa hρb)).2

open HermitianSectionL2 in
/-- Actual Euclidean local representative of every element of the original
global L2 completion, localized with the fixed cutoff. -/
def chartL2 [CompleteSpace F] (g : SmoothRiemannianMetric I M)
    (a b : M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) :
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) →L[ℂ] Lp F 2 (volume : Measure EuStd) :=
  (smoothChartL2CLM I g a b hρ hρa hρb).fromCompletion

open HermitianSectionL2 in
theorem chartL2_smoothEmbedding [CompleteSpace F] (g : SmoothRiemannianMetric I M)
    (a b : M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    chartL2 I g a b hρ hρa hρb (smoothEmbedding I _ s) =
      smoothChartL2 I g a b hρ hρa hρb s :=
  ContinuousLinearMap.fromCompletion_apply_coe _ _


end Analytic

end Bundle

end IndexTheory.Index.HermitianSectionChartL2

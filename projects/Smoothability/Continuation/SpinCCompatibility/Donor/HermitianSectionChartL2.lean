import Continuation.SpinCCompatibility.Donor.ChartTarget

/-! Selected donor chart data for the actual H1 graph. -/

noncomputable section
namespace IndexTheory.Index.HermitianSectionChartL2
open Bundle Filter Function MeasureTheory Set
open IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology ENNReal
open scoped IndexTheory.Index.ComplexSmoothSections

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
  have hc := hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono
    (by simpa only [extChartAt_source] using hKa))
  have hci : IsCompact ((fun x => toEuclidean (extChartAt I a x)) '' K) := by
    simpa only [Set.image_image] using hc.image toEuclidean.continuous
  exact closure_minimal (pushed_support_subset I a hu) hci.isClosed

theorem pushed_hasCompactSupport (a : M) {u : M → F} {K : Set M}
    (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source) (hu : tsupport u ⊆ K) :
    HasCompactSupport (pushed I a u) := by
  have hc := hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono
    (by simpa only [extChartAt_source] using hKa))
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
private local instance chartL2Borel : MeasurableSpace M := borel M
private local instance chartL2BorelSpace : BorelSpace M := ⟨rfl⟩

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
open HermitianSectionL2 in
def smoothChartL2 (g : SmoothRiemannianMetric I M)
    (a b : M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) :
    SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
      Lp F 2 (volume : Measure EuStd) where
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

end Analytic
end Bundle
end IndexTheory.Index.HermitianSectionChartL2
end

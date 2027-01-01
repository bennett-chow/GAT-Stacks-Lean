import IndexTheory.Index.SpinorH2ChartDerivatives4
import IndexTheory.Index.SpinorH1ChartL4Four
import IndexTheory.Index.HermitianSectionH2


/-! A fixed-support, four-dimensional vector W²,² to L8 estimate.
The support set may be empty or have zero volume. Constants precede the function.
Ordered second derivatives are inner index i, then outer index j. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.EuclideanSobolevEight
open MeasureTheory
open scoped ContDiff ENNReal NNReal
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private local instance : Fact ((1 : ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "dirs" => (fun i : Fin n => EuclideanSpace.single i (1 : ℝ))

/-- A single fixed-support constant bounds the genuine L8 norm by all ordered
second-coordinate L2 norms, producing every required Lp membership. -/
theorem exists_uniform_L8_le_ordered_second_L2 (hn : n = 4)
    (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → F), ContDiff ℝ ∞ u → tsupport u ⊆ K →
      ∃ hu8 : MemLp u 8 volume,
      ∃ hdd2 : ∀ i j : Fin n, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ u y (dirs i)) x (dirs j)) 2 volume,
        ‖hu8.toLp u‖ ≤ C * ∑ i : Fin n, ∑ j : Fin n, ‖(hdd2 i j).toLp _‖ := by
  classical
  obtain ⟨C4, hC4, hFour⟩ :=
    EuclideanSobolevFour.exists_uniform_L4_le_coordinate_L2 (F := F) hn
  let C8 : ℝ≥0 := SNormLESNormFDerivOfEqConst F (volume : Measure E) (8 / 3)
  let m : ℝ := ((volume K : ℝ≥0∞) ^ (1 / 8 : ℝ)).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  refine ⟨(C8 : ℝ) * C4 * m, mul_nonneg (mul_nonneg C8.coe_nonneg hC4) hm, ?_⟩
  intro u hu huK
  have hc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport u) huK
  have hu8 : MemLp u 8 volume := hu.continuous.memLp_of_hasCompactSupport hc
  have hdi (i : Fin n) : ContDiff ℝ ∞ (fun x => fderiv ℝ u x (dirs i)) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  choose hdi4 hdd2 hdiBound using fun i : Fin n =>
    hFour (fun x => fderiv ℝ u x (dirs i)) (hdi i) (hc.fderiv_apply ℝ (dirs i))
  have hd4 : MemLp (fderiv ℝ u) 4 volume :=
    (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hdq : MemLp (fderiv ℝ u) ((8 : ℝ≥0∞) / 3) volume :=
    (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hcoord : eLpNorm (fderiv ℝ u) 4 volume ≤
      ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ u x (dirs i)) 4 volume := by
    calc
      _ ≤ eLpNorm (fun x => ∑ i : Fin n, ‖fderiv ℝ u x (dirs i)‖) 4 volume :=
        eLpNorm_mono_real hd4.aestronglyMeasurable fun x =>
          EuclideanSobolevFour.norm_le_sum_coordinate (fderiv ℝ u x)
      _ ≤ ∑ i : Fin n, eLpNorm (fun x => ‖fderiv ℝ u x (dirs i)‖) 4 volume := by
        simpa only [Finset.sum_fn] using
          (eLpNorm_sum_le (μ := (volume : Measure E)) (p := 4)
            (f := fun i : Fin n => fun x => ‖fderiv ℝ u x (dirs i)‖)
            (s := Finset.univ) (by norm_num))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact eLpNorm_norm _ (hdi4 i).aestronglyMeasurable
  have hcoordReal : ‖hd4.toLp (fderiv ℝ u)‖ ≤
      ∑ i : Fin n, ‖(hdi4 i).toLp _‖ := by
    have h := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun i _ => (hdi4 i).ne) hcoord
    simpa [Lp.norm_toLp, ENNReal.toReal_sum fun i _ => (hdi4 i).ne] using h
  have hdBound : ‖hd4.toLp (fderiv ℝ u)‖ ≤
      C4 * ∑ i : Fin n, ∑ j : Fin n, ‖(hdd2 i j).toLp _‖ := by
    exact hcoordReal.trans ((Finset.sum_le_sum fun i _ => hdiBound i).trans_eq
      (Finset.mul_sum Finset.univ _ _).symm)
  have hdSupport : Function.support (fderiv ℝ u) ⊆ K :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans huK)
  have hCompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := (volume : Measure E).restrict K) (f := fderiv ℝ u)
    (p := (8 : ℝ≥0∞) / 3) (q := 4) (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)
      hd4.aestronglyMeasurable.restrict
  rw [eLpNorm_restrict_eq_of_support_subset hd4.aestronglyMeasurable hdSupport,
    eLpNorm_restrict_eq_of_support_subset hd4.aestronglyMeasurable hdSupport] at hCompare
  norm_num only [Measure.restrict_apply_univ, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    one_div, inv_div, div_sub_div_same, sub_self, div_self, sub_eq_add_neg] at hCompare
  have hCompare' : eLpNorm (fderiv ℝ u) ((8 : ℝ≥0∞) / 3) volume ≤
      eLpNorm (fderiv ℝ u) 4 volume * (volume K) ^ (1 / 8 : ℝ) := by
    exact hCompare
  have hvol : (volume K : ℝ≥0∞) ^ (1 / 8 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have hCompareReal : (eLpNorm (fderiv ℝ u) ((8 : ℝ≥0∞) / 3) volume).toReal ≤
      ‖hd4.toLp (fderiv ℝ u)‖ * m := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hd4.ne hvol) hCompare'
    simpa [Lp.norm_toLp, ENNReal.toReal_mul, m] using h
  have hdim : Module.finrank ℝ E = 4 := by simpa using hn
  have hGNS := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E)
    (hu.of_le (by simp) : ContDiff ℝ 1 u) hc
    (p := (8 / 3 : ℝ≥0)) (p' := (8 : ℝ≥0))
    (by exact_mod_cast (show (1 : ℝ) ≤ 8 / 3 by norm_num))
    (by rw [hdim]; norm_num) (by rw [hdim]; norm_num)
  have hGNS' : eLpNorm u 8 volume ≤ (C8 : ℝ≥0∞) *
      eLpNorm (fderiv ℝ u) ((8 : ℝ≥0∞) / 3) volume := by
    simpa [C8] using hGNS
  have hGNSReal : ‖hu8.toLp u‖ ≤ (C8 : ℝ) *
      (eLpNorm (fderiv ℝ u) ((8 : ℝ≥0∞) / 3) volume).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (show (C8 : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top) hdq.ne) hGNS'
    simpa [Lp.norm_toLp, ENNReal.toReal_mul, C8] using h
  refine ⟨hu8, hdd2, ?_⟩
  calc
    _ ≤ (C8 : ℝ) * (‖hd4.toLp (fderiv ℝ u)‖ * m) :=
      hGNSReal.trans (mul_le_mul_of_nonneg_left hCompareReal C8.coe_nonneg)
    _ ≤ (C8 : ℝ) * ((C4 * ∑ i, ∑ j, ‖(hdd2 i j).toLp _‖) * m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdBound hm) C8.coe_nonneg
    _ = _ := by ring

end IndexTheory.Index.EuclideanSobolevEight


/-! Ordinary L8 coordinates of original smooth sections and their completion.
The L8 representative is compared with the existing chartL2 using one original
smooth sequence and uniqueness of convergence in measure, never an identification
between the two Lp carriers. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionChartL8
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH2
open scoped Manifold ContDiff Topology ENNReal
private local instance : Fact ((1 : ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
  [SecondCountableTopology F]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F] in
/-- The literal smooth cutoff coordinates have an ordinary full-volume L8 class. -/
theorem chartCoordinates_memLp_eight (c d : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hc : tsupport χ ⊆ (chartAt H c).source)
    (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet)
    (s : ContMDiffSection I F ∞ V) :
    MemLp (chartCoordinatesLinear I c d χ s) 8 volume :=
  (chartCoordinates_contDiff I c d hχ hc hd s).continuous.memLp_of_hasCompactSupport
    (chartCoordinates_hasCompactSupport I c d hc s)

/-- Actual cutoff coordinates, with ordinary Euclidean L8 as target. This is
complex linear on the original smooth-section carrier. -/
def smoothChartL8 (g : SmoothRiemannianMetric I M)
    (a b : M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) :
    SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ] Lp F 8 (volume : Measure EuStd) where
  toFun s := (chartCoordinates_memLp_eight I a b hρ hρa hρb (toSection I _ s)).toLp
    (chartCoordinatesLinear I a b ρ (toSection I _ s))
  map_add' s t := by
    apply Lp.ext
    filter_upwards [(chartCoordinates_memLp_eight I a b hρ hρa hρb (toSection I _ (s + t))).coeFn_toLp,
      (chartCoordinates_memLp_eight I a b hρ hρa hρb (toSection I _ s)).coeFn_toLp,
      (chartCoordinates_memLp_eight I a b hρ hρa hρb (toSection I _ t)).coeFn_toLp,
      Lp.coeFn_add
        ((chartCoordinates_memLp_eight I a b hρ hρa hρb (toSection I _ s)).toLp _)
        ((chartCoordinates_memLp_eight I a b hρ hρa hρb (toSection I _ t)).toLp _)]
      with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((chartCoordinatesLinear I a b ρ).map_add (toSection I _ s) (toSection I _ t)) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(chartCoordinates_memLp_eight I a b hρ hρa hρb (toSection I _ (z • s))).coeFn_toLp,
      (chartCoordinates_memLp_eight I a b hρ hρa hρb (toSection I _ s)).coeFn_toLp,
      Lp.coeFn_smul z ((chartCoordinates_memLp_eight I a b hρ hρa hρb (toSection I _ s)).toLp _)]
      with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((chartCoordinatesLinear I a b ρ).map_smul z (toSection I _ s)) y

omit [UnitaryAtlas F V] [SecondCountableTopology F] in
/-- Both ordinary Lp classes represent the SAME actual smooth chart coordinates. -/
theorem smoothChartL8_ae_smoothChartL2 (g : SmoothRiemannianMetric I M)
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hc : tsupport χ ⊆ (chartAt H c).source)
    (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    (smoothChartL8 I g c d hχ hc hd s : EuStd → F) =ᵐ[volume]
      (smoothChartL2 I g c d hχ hc hd s : EuStd → F) :=
  (chartCoordinates_memLp_eight I c d hχ hc hd (toSection I _ s)).coeFn_toLp.trans
    (chartCoordinates_memLp I c d hχ hc hd (toSection I _ s)).coeFn_toLp.symm

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
  (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (hc : tsupport χ ⊆ (chartAt H c).source)
  (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet)

private local instance h2NormedSpace :
    NormedSpace ℂ (H2 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance

/-- A proved smooth estimate extends uniquely to ORIGINAL H2. One original
smooth sequence identifies its L8 representative with the SAME existing
chartL2 of the old inclusion; the Lp carriers themselves remain distinct. -/
theorem exists_unique_completed_chartL8_of_bound [CompleteSpace F]
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      ‖smoothChartL8 I g c d hχ hc hd s‖ ≤ K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) :
    ∃! T : H2 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
        Lp F 8 (volume : Measure EuStd),
      (∀ s, T (smoothEmbeddingH2 I g ρ a b ha hb s) = smoothChartL8 I g c d hχ hc hd s) ∧
      (∀ u, (T u : EuStd → F) =ᵐ[volume]
        (chartL2 I g c d hχ hc hd (inclusion I g ρ a b ha hb u) : EuStd → F)) ∧
      ‖T‖ ≤ K := by
  let f := smoothChartL8 I g c d hχ hc hd
  let e := smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hb
  have hdense : DenseRange e := denseRange_smoothEmbeddingH2 I g ρ a b ha hb
  have hbnd : ∀ s, ‖f s‖ ≤ K * ‖e s‖ := hbound
  let T := f.extendOfNorm e
  have hT (s) : T (e s) = f s := LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  refine ⟨T,⟨hT,?_,LinearMap.opNorm_extendOfNorm_le hdense hK hbnd⟩,?_⟩
  · intro u
    obtain ⟨s,hs⟩ := exists_smooth_sequence I g ρ a b ha hb u
    have ht : Tendsto (fun n => e (s n)) atTop (𝓝 u) := tendsto_subtype_rng.mpr hs
    have height := tendstoInMeasure_of_tendsto_Lp ((T.continuous.tendsto u).comp ht)
    have htwo := tendstoInMeasure_of_tendsto_Lp
      (((chartL2 I g c d hχ hc hd).continuous.tendsto _).comp
        (((inclusion I g ρ a b ha hb).continuous.tendsto u).comp ht))
    have hsame (n : ℕ) : (T (e (s n)) : EuStd → F) =ᵐ[volume]
        (chartL2 I g c d hχ hc hd (inclusion I g ρ a b ha hb (e (s n))) : EuStd → F) := by
      rw [hT]
      change (smoothChartL8 I g c d hχ hc hd (s n) : EuStd → F) =ᵐ[volume] _
      rw [inclusion_smoothEmbedding,chartL2_smoothEmbedding]
      exact smoothChartL8_ae_smoothChartL2 I g c d hχ hc hd (s n)
    exact tendstoInMeasure_ae_unique (height.congr_left hsame) htwo
  · intro Q hQ
    exact (LinearMap.extendOfNorm_unique hdense K hbnd Q
      (by apply LinearMap.ext; intro s; exact hQ.1 s)).symm

end IndexTheory.Index.HermitianSectionChartL8

noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.ChartL8Four
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH2 HermitianSectionChartL2 WeakDirac4
open HermitianSectionChartL8
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun i : Fin (Module.finrank ℝ E4) => EuclideanSpace.single i (1 : ℝ))
private local instance : Fact ((1 : ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance positiveH2NormedSpace :
    NormedSpace ℂ (H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance
private local instance negativeH2NormedSpace :
    NormedSpace ℂ (H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance

include q hm hq in
/-- A genuine uniform L8 estimate for the actual cutoff coordinates, controlled
by the literal original H2 norm. The fixed compact support and all ordered
second-jet bounds are derived before the section is quantified. -/
theorem exists_positive_smooth_chartL8_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothChartL8 I g c d χ.contMDiff hc hd s‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  classical
  let K : Set EuStd := (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := by
    have hbase := (image_extChartAt_compact_subset_target_of_subset (I := I)
      (isClosed_tsupport (χ : M → ℝ)).isCompact hc).1
    simpa only [K,Set.image_image] using hbase.image toEuclidean.continuous
  have hGNS := EuclideanSobolevEight.exists_uniform_L8_le_ordered_second_L2
    (n := Module.finrank ℝ E4) (F := positiveSpinors) (by simp) K hK
  rcases hGNS with ⟨B,hB,hSob⟩
  have hDInfo (i j : Fin (Module.finrank ℝ E4)) :=
    H2ChartDerivatives4.exists_arbitrary_cutoff_secondDerivative_le_H2
      g q hm hq ρ a b ha hb c d χ hc hd (dirs i) (dirs j)
  choose D hD hPos hNeg using hDInfo
  refine ⟨B * ∑ i, ∑ j, D i j,
    mul_nonneg hB (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hD i j),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let u : EuStd → positiveSpinors := chartCoordinatesLinear I c d χ (toSection I μ s)
  have hu := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I μ s)
  have huc : tsupport u ⊆ K :=
    pushed_tsupport_subset I c (isClosed_tsupport (χ : M → ℝ)).isCompact hc
      (cutoffCoordinates_tsupport I d χ (toSection I μ s))
  have hS := hSob u hu huc
  rcases hS with ⟨hu8,hdd2,hineq⟩
  have hj (i j : Fin (Module.finrank ℝ E4)) :
      ‖(hdd2 i j).toLp _‖ ≤ D i j * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    hPos i j s
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj i j))
  have hscalar (x : ℝ) : B * (∑ i, ∑ j, D i j * x) = (B * ∑ i, ∑ j, D i j) * x := by
    simp only [← Finset.sum_mul]
    rw [mul_assoc]
  exact hineq.trans ((mul_le_mul_of_nonneg_left hsum hB).trans_eq (hscalar _))

include q hm hq in
/-- The actual original-H2 map into ordinary cutoff L8, with AE representative
in the SAME pre-existing chartL2 class of the original global inclusion. -/
theorem exists_unique_positive_chartL8 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb →L[ℂ] Lp positiveSpinors 8 (volume : Measure EuStd),
      (∀ s : PositiveSmoothL2 C g,
        T (smoothEmbeddingH2 I g ρ a b ha hb s) = smoothChartL8 I g c d χ.contMDiff hc hd s) ∧
      (∀ u, (T u : EuStd → positiveSpinors) =ᵐ[volume]
        (chartL2 I g c d χ.contMDiff hc hd
          (HermitianSectionH2.inclusion I g ρ a b ha hb u) : EuStd → positiveSpinors)) ∧
      ‖T‖ ≤ K := by
  have hInfo := exists_positive_smooth_chartL8_bound g q hm hq ρ a b ha hb c d χ hc hd
  rcases hInfo with ⟨K,hK,hbound⟩
  exact ⟨K,hK,exists_unique_completed_chartL8_of_bound I g ρ a b ha hb c d χ.contMDiff hc hd hK hbound⟩

include q hm hq in
/-- A genuine uniform L8 estimate for the actual cutoff coordinates, controlled
by the literal original H2 norm. The fixed compact support and all ordered
second-jet bounds are derived before the section is quantified. -/
theorem exists_negative_smooth_chartL8_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothChartL8 I g c d χ.contMDiff hc hd s‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  classical
  let K : Set EuStd := (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := by
    have hbase := (image_extChartAt_compact_subset_target_of_subset (I := I)
      (isClosed_tsupport (χ : M → ℝ)).isCompact hc).1
    simpa only [K,Set.image_image] using hbase.image toEuclidean.continuous
  have hGNS := EuclideanSobolevEight.exists_uniform_L8_le_ordered_second_L2
    (n := Module.finrank ℝ E4) (F := negativeSpinors) (by simp) K hK
  rcases hGNS with ⟨B,hB,hSob⟩
  have hDInfo (i j : Fin (Module.finrank ℝ E4)) :=
    H2ChartDerivatives4.exists_arbitrary_cutoff_secondDerivative_le_H2
      g q hm hq ρ a b ha hb c d χ hc hd (dirs i) (dirs j)
  choose D hD hPos hNeg using hDInfo
  refine ⟨B * ∑ i, ∑ j, D i j,
    mul_nonneg hB (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hD i j),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let u : EuStd → negativeSpinors := chartCoordinatesLinear I c d χ (toSection I μ s)
  have hu := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I μ s)
  have huc : tsupport u ⊆ K :=
    pushed_tsupport_subset I c (isClosed_tsupport (χ : M → ℝ)).isCompact hc
      (cutoffCoordinates_tsupport I d χ (toSection I μ s))
  have hS := hSob u hu huc
  rcases hS with ⟨hu8,hdd2,hineq⟩
  have hj (i j : Fin (Module.finrank ℝ E4)) :
      ‖(hdd2 i j).toLp _‖ ≤ D i j * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    hNeg i j s
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj i j))
  have hscalar (x : ℝ) : B * (∑ i, ∑ j, D i j * x) = (B * ∑ i, ∑ j, D i j) * x := by
    simp only [← Finset.sum_mul]
    rw [mul_assoc]
  exact hineq.trans ((mul_le_mul_of_nonneg_left hsum hB).trans_eq (hscalar _))

include q hm hq in
/-- The actual original-H2 map into ordinary cutoff L8, with AE representative
in the SAME pre-existing chartL2 class of the original global inclusion. -/
theorem exists_unique_negative_chartL8 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb →L[ℂ] Lp negativeSpinors 8 (volume : Measure EuStd),
      (∀ s : NegativeSmoothL2 C g,
        T (smoothEmbeddingH2 I g ρ a b ha hb s) = smoothChartL8 I g c d χ.contMDiff hc hd s) ∧
      (∀ u, (T u : EuStd → negativeSpinors) =ᵐ[volume]
        (chartL2 I g c d χ.contMDiff hc hd
          (HermitianSectionH2.inclusion I g ρ a b ha hb u) : EuStd → negativeSpinors)) ∧
      ‖T‖ ≤ K := by
  have hInfo := exists_negative_smooth_chartL8_bound g q hm hq ρ a b ha hb c d χ hc hd
  rcases hInfo with ⟨K,hK,hbound⟩
  exact ⟨K,hK,exists_unique_completed_chartL8_of_bound I g ρ a b ha hb c d χ.contMDiff hc hd hK hbound⟩

end IndexTheory.Index.Spin4.ChartL8Four

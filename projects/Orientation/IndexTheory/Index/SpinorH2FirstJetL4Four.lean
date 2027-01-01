import IndexTheory.Index.SpinorH2ChartDerivatives4
import IndexTheory.Index.SpinorH1ChartL4Four
import IndexTheory.Index.HermitianSectionH2


/-! Genuine first cutoff derivatives of original smooth sections in ordinary L4.
The L4 and existing L2 classes have the same actual derivative representative.
No bound or completion is an input to these smooth-carrier constructions. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionDerivativeL4
open Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH2 HermitianSectionChartL2
open scoped Manifold ContDiff ENNReal
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
/-- Each actual first cutoff derivative is an ordinary full-volume L4 function. -/
theorem derivativeCoordinates_memLp_four (c d : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hc : tsupport χ ⊆ (chartAt H c).source)
    (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet)
    (s : ContMDiffSection I F ∞ V) (v : EuStd) :
    MemLp (fun y => fderiv ℝ (chartCoordinatesLinear I c d χ s) y v) 4 volume :=
  (derivativeCoordinates_contDiff I c d hχ hc hd s v).continuous.memLp_of_hasCompactSupport
    ((chartCoordinates_hasCompactSupport I c d hc s).fderiv_apply ℝ v)

/-- First cutoff differentiation is complex linear on the actual SmoothL2 carrier,
with the ordinary Euclidean L4 space as target. -/
def smoothDerivativeL4 (g : SmoothRiemannianMetric I M)
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hc : tsupport χ ⊆ (chartAt H c).source)
    (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet) (v : EuStd) :
    SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
      Lp F 4 (volume : Measure EuStd) where
  toFun s := (derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ s) v).toLp
    (fun y => fderiv ℝ (chartCoordinatesLinear I c d χ (toSection I _ s)) y v)
  map_add' s t := by
    apply Lp.ext
    filter_upwards [
      (derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ (s+t)) v).coeFn_toLp,
      (derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ s) v).coeFn_toLp,
      (derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ t) v).coeFn_toLp,
      Lp.coeFn_add
        ((derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ s) v).toLp _)
        ((derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ t) v).toLp _)]
      with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((derivativeCoordinatesLinear I c d hχ hc hd v).map_add
      (toSection I _ s) (toSection I _ t)) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [
      (derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ (z • s)) v).coeFn_toLp,
      (derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ s) v).coeFn_toLp,
      Lp.coeFn_smul z
        ((derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ s) v).toLp _)]
      with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((derivativeCoordinatesLinear I c d hχ hc hd v).map_smul
      z (toSection I _ s)) y

omit [UnitaryAtlas F V] [SecondCountableTopology F] in
/-- The L4 and pre-existing L2 classes represent the same actual first derivative. -/
theorem smoothDerivativeL4_ae_derivativeL2 (g : SmoothRiemannianMetric I M)
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hc : tsupport χ ⊆ (chartAt H c).source)
    (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet) (v : EuStd)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    (smoothDerivativeL4 I g c d hχ hc hd v s : EuStd → F) =ᵐ[volume]
      (derivativeL2Linear I c d hχ hc hd v (toSection I _ s) : EuStd → F) :=
  (derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ s) v).coeFn_toLp.trans
    (chartCoordinates_fderiv_memLp I c d hχ hc hd (toSection I _ s) v).coeFn_toLp.symm

end IndexTheory.Index.HermitianSectionDerivativeL4

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionDerivativeL4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH2
open scoped Manifold ContDiff Topology ENNReal
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
private local instance completedVolumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance completedVolumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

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

omit [SecondCountableTopology F] in
/-- Extend a proved first-derivative L4 estimate on the literal original H2.
A bounded old-L2 derivative map is identified by its genuine smooth values;
one original H2 sequence then proves AE compatibility with its L4 extension. -/
theorem exists_unique_completed_derivativeL4_of_bound [CompleteSpace F] (v : EuStd)
    (Q : H2 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
      Lp F 2 (volume : Measure EuStd))
    (hQ : ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      Q (smoothEmbeddingH2 I g ρ a b ha hb s) =
        HermitianSectionH1.derivativeL2Linear I c d hχ hc hd v (toSection I _ s))
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      ‖smoothDerivativeL4 I g c d hχ hc hd v s‖ ≤ K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖) :
    ∃! T : H2 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
      Lp F 4 (volume : Measure EuStd),
      (∀ s, T (smoothEmbeddingH2 I g ρ a b ha hb s) = smoothDerivativeL4 I g c d hχ hc hd v s) ∧
      (∀ u, (T u : EuStd → F) =ᵐ[volume] (Q u : EuStd → F)) ∧ ‖T‖ ≤ K := by
  let f := smoothDerivativeL4 I g c d hχ hc hd v
  let e := smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hb
  have hdense : DenseRange e := denseRange_smoothEmbeddingH2 I g ρ a b ha hb
  have hbnd : ∀ s, ‖f s‖ ≤ K * ‖e s‖ := hbound
  let T := f.extendOfNorm e
  have hT (s) : T (e s) = f s := LinearMap.extendOfNorm_eq hdense ⟨K,hbnd⟩ s
  refine ⟨T,⟨hT,?_,LinearMap.opNorm_extendOfNorm_le hdense hK hbnd⟩,?_⟩
  · intro u
    obtain ⟨s,hs⟩ := exists_smooth_sequence I g ρ a b ha hb u
    have ht : Tendsto (fun n => e (s n)) atTop (𝓝 u) := tendsto_subtype_rng.mpr hs
    have hfour := tendstoInMeasure_of_tendsto_Lp ((T.continuous.tendsto u).comp ht)
    have htwo := tendstoInMeasure_of_tendsto_Lp ((Q.continuous.tendsto u).comp ht)
    have hsame (n : ℕ) : (T (e (s n)) : EuStd → F) =ᵐ[volume] (Q (e (s n)) : EuStd → F) := by
      rw [hT]
      change (smoothDerivativeL4 I g c d hχ hc hd v (s n) : EuStd → F) =ᵐ[volume] _
      rw [hQ]
      exact smoothDerivativeL4_ae_derivativeL2 I g c d hχ hc hd v (s n)
    exact tendstoInMeasure_ae_unique (hfour.congr_left hsame) htwo
  · intro T' hT'
    exact (LinearMap.extendOfNorm_unique hdense K hbnd T'
      (by apply LinearMap.ext; intro s; exact hT'.1 s)).symm

end IndexTheory.Index.HermitianSectionDerivativeL4

noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.FirstJetL4Four
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH2 HermitianSectionChartL2 WeakDirac4
open HermitianSectionDerivativeL4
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
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd)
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

private local instance : NormedSpace ℂ
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance

private local instance : NormedSpace ℂ
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance

include q hm hq in
/-- The arbitrary fixed-direction first cutoff derivative has a genuine L4
bound by the literal H2 norm, from actual ordered second-cutoff estimates. -/
theorem exists_positive_smooth_derivativeL4_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothDerivativeL4 I g c d χ.contMDiff hc hd v s‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  classical
  have hGNS := EuclideanSobolevFour.exists_uniform_L4_le_coordinate_L2
    (n := Module.finrank ℝ E4) (F := positiveSpinors) (by simp)
  rcases hGNS with ⟨B,hB,hSob⟩
  have hDInfo (j : Fin (Module.finrank ℝ E4)) :=
    H2ChartDerivatives4.exists_arbitrary_cutoff_secondDerivative_le_H2
      g q hm hq ρ a b ha hb c d χ hc hd v (dirs j)
  choose D hD hPos hNeg using hDInfo
  refine ⟨B * ∑ j, D j,mul_nonneg hB (Finset.sum_nonneg fun j _ => hD j),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let u : EuStd → positiveSpinors := fun x =>
    fderiv ℝ (chartCoordinatesLinear I c d χ (toSection I μ s)) x v
  have hu := derivativeCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I μ s) v
  have huc : HasCompactSupport u :=
    (chartCoordinates_hasCompactSupport I c d hc (toSection I μ s)).fderiv_apply ℝ v
  have hS := hSob u hu huc
  rcases hS with ⟨hu4,hdd2,hineq⟩
  have hj (j : Fin (Module.finrank ℝ E4)) :
      ‖(hdd2 j).toLp _‖ ≤ D j * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    hPos j s
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  have hscalar (x : ℝ) : B * (∑ j, D j * x) = (B * ∑ j, D j) * x := by
    rw [← Finset.sum_mul, mul_assoc]
  exact hineq.trans ((mul_le_mul_of_nonneg_left hsum hB).trans_eq (hscalar _))

include q hm hq in
/-- Original H2 has an actual first-cutoff-derivative L4 map. Its representative
agrees AE with the existing H1 derivative of toH1(u), for the supplied actual
smooth connection A and regularity R; no new weak-derivative premise appears. -/
theorem exists_unique_positive_H2_derivativeL4
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb →L[ℂ] Lp positiveSpinors 4 (volume : Measure EuStd),
      (∀ s : PositiveSmoothL2 C g,
        T (smoothEmbeddingH2 I g ρ a b ha hb s) = smoothDerivativeL4 I g c d χ.contMDiff hc hd v s) ∧
      (∀ u, (T u : EuStd → positiveSpinors) =ᵐ[volume]
        (H1ChartDerivatives4.positiveDerivative A g q R ρ a b ha hb c d χ hc hd v
          (toH1 I g ρ a b ha hb u) : EuStd → positiveSpinors)) ∧ ‖T‖ ≤ K := by
  have hInfo := exists_positive_smooth_derivativeL4_bound g q hm hq ρ a b ha hb c d χ hc hd v
  rcases hInfo with ⟨K,hK,hbound⟩
  let Q : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp positiveSpinors 2 (volume : Measure EuStd) :=
    (H1ChartDerivatives4.positiveDerivative A g q R ρ a b ha hb c d χ hc hd v).comp
      (toH1 I g ρ a b ha hb)
  have hQ (s : PositiveSmoothL2 C g) :
      Q (smoothEmbeddingH2 I g ρ a b ha hb s) =
        derivativeL2Linear I c d χ.contMDiff hc hd v (toSection I _ s) := by
    change H1ChartDerivatives4.positiveDerivative A g q R ρ a b ha hb c d χ hc hd v
      (smoothEmbeddingH1 I g ρ a b ha hb s) = _
    exact H1ChartDerivatives4.positiveDerivative_smooth A g q R ρ a b ha hb c d χ hc hd v s
  exact ⟨K,hK,exists_unique_completed_derivativeL4_of_bound I g ρ a b ha hb c d χ.contMDiff hc hd v Q hQ hK hbound⟩

include q hm hq in
/-- The arbitrary fixed-direction first cutoff derivative has a genuine L4
bound by the literal H2 norm, from actual ordered second-cutoff estimates. -/
theorem exists_negative_smooth_derivativeL4_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothDerivativeL4 I g c d χ.contMDiff hc hd v s‖ ≤
        K * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  classical
  have hGNS := EuclideanSobolevFour.exists_uniform_L4_le_coordinate_L2
    (n := Module.finrank ℝ E4) (F := negativeSpinors) (by simp)
  rcases hGNS with ⟨B,hB,hSob⟩
  have hDInfo (j : Fin (Module.finrank ℝ E4)) :=
    H2ChartDerivatives4.exists_arbitrary_cutoff_secondDerivative_le_H2
      g q hm hq ρ a b ha hb c d χ hc hd v (dirs j)
  choose D hD hPos hNeg using hDInfo
  refine ⟨B * ∑ j, D j,mul_nonneg hB (Finset.sum_nonneg fun j _ => hD j),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let u : EuStd → negativeSpinors := fun x =>
    fderiv ℝ (chartCoordinatesLinear I c d χ (toSection I μ s)) x v
  have hu := derivativeCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I μ s) v
  have huc : HasCompactSupport u :=
    (chartCoordinates_hasCompactSupport I c d hc (toSection I μ s)).fderiv_apply ℝ v
  have hS := hSob u hu huc
  rcases hS with ⟨hu4,hdd2,hineq⟩
  have hj (j : Fin (Module.finrank ℝ E4)) :
      ‖(hdd2 j).toLp _‖ ≤ D j * ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ :=
    hNeg j s
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  have hscalar (x : ℝ) : B * (∑ j, D j * x) = (B * ∑ j, D j) * x := by
    rw [← Finset.sum_mul, mul_assoc]
  exact hineq.trans ((mul_le_mul_of_nonneg_left hsum hB).trans_eq (hscalar _))

include q hm hq in
/-- Original H2 has an actual first-cutoff-derivative L4 map. Its representative
agrees AE with the existing H1 derivative of toH1(u), for the supplied actual
smooth connection A and regularity R; no new weak-derivative premise appears. -/
theorem exists_unique_negative_H2_derivativeL4
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb →L[ℂ] Lp negativeSpinors 4 (volume : Measure EuStd),
      (∀ s : NegativeSmoothL2 C g,
        T (smoothEmbeddingH2 I g ρ a b ha hb s) = smoothDerivativeL4 I g c d χ.contMDiff hc hd v s) ∧
      (∀ u, (T u : EuStd → negativeSpinors) =ᵐ[volume]
        (H1ChartDerivatives4.negativeDerivative A g q R ρ a b ha hb c d χ hc hd v
          (toH1 I g ρ a b ha hb u) : EuStd → negativeSpinors)) ∧ ‖T‖ ≤ K := by
  have hInfo := exists_negative_smooth_derivativeL4_bound g q hm hq ρ a b ha hb c d χ hc hd v
  rcases hInfo with ⟨K,hK,hbound⟩
  let Q : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℂ]
      Lp negativeSpinors 2 (volume : Measure EuStd) :=
    (H1ChartDerivatives4.negativeDerivative A g q R ρ a b ha hb c d χ hc hd v).comp
      (toH1 I g ρ a b ha hb)
  have hQ (s : NegativeSmoothL2 C g) :
      Q (smoothEmbeddingH2 I g ρ a b ha hb s) =
        derivativeL2Linear I c d χ.contMDiff hc hd v (toSection I _ s) := by
    change H1ChartDerivatives4.negativeDerivative A g q R ρ a b ha hb c d χ hc hd v
      (smoothEmbeddingH1 I g ρ a b ha hb s) = _
    exact H1ChartDerivatives4.negativeDerivative_smooth A g q R ρ a b ha hb c d χ hc hd v s
  exact ⟨K,hK,exists_unique_completed_derivativeL4_of_bound I g ρ a b ha hb c d χ.contMDiff hc hd v Q hQ hK hbound⟩

end IndexTheory.Index.Spin4.FirstJetL4Four

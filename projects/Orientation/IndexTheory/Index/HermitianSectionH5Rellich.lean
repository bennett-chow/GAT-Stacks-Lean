import IndexTheory.Index.HermitianSectionH5
import IndexTheory.Index.HermitianSectionH4Rellich

/-! Compactness of the literal minimal H5-to-existing-H4 projection, by actual
fixed cutoff coordinates and the existing Euclidean finite-family Rellich theorem.
No connection, Dirac estimate or weak-domain characterization is assumed. -/
noncomputable section
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionH5Rellich
open Bundle Filter Function MeasureTheory Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology ENNReal

private theorem scalar_graph_norm_bound {T : Type*} [Fintype T]
    (x y : ℝ) (v : T → ℝ) (hy : 0 ≤ y)
    (hv : ∀ t, 0 ≤ v t) (heq : x^2 = y^2 + ∑ t, (v t)^2) :
    x ≤ y + ∑ t, v t := by
  have hs := Finset.sum_nonneg (fun t (_ : t ∈ Finset.univ) => hv t)
  have hs2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun t _ => hv t)
  nlinarith only [heq,hs2,hy,hs,mul_nonneg hy hs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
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

private local instance lowerNormedAddCommGroup :
    NormedAddCommGroup (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
private local instance lowerInnerProductSpace :
    InnerProductSpace ℂ (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH4.h4InnerProductSpace I g ρ a b ha hb
private local instance lowerNormedSpace :
    NormedSpace ℂ (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) :=
  (lowerInnerProductSpace (F := F) (V := V) I g ρ a b ha hb).toNormedSpace
private local instance lowerComplete [CompleteSpace F] :
    CompleteSpace (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH4.h4Complete I g ρ a b ha hb
private local instance higherNormedAddCommGroup :
    NormedAddCommGroup (HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
private local instance higherInnerProductSpace :
    InnerProductSpace ℂ (HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH5.h5InnerProductSpace I g ρ a b ha hb
private local instance higherNormedSpace :
    NormedSpace ℂ (HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedSpace (F := F) (V := V) I g ρ a b ha hb

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Each existing ordered fourth coordinate is bounded by the literal H5 norm. -/
theorem fourthJet_coordinate_norm_le_H5
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k l m : Fin (Module.finrank ℝ E)) :
    ‖(HermitianSectionH4.graphMap I g ρ a b ha hb s).snd (j,i,k,l,m)‖ ≤
      ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s‖ :=
  (HermitianSectionH4Rellich.fourthJet_coordinate_norm_le_H4 I g ρ a b ha hb s j i k l m).trans
    (HermitianSectionH5.toH4_norm_le I g ρ a b ha hb
      (HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s))

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Every actual fifth coordinate is bounded by the same inherited graph norm. -/
theorem fifthJet_coordinate_norm_le_H5
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k l m p : Fin (Module.finrank ℝ E)) :
    ‖HermitianSectionH5.fifthDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) (EuclideanSpace.single p 1) (toSection I _ s)‖ ≤
      ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  change ‖(HermitianSectionH5.graphMap I g ρ a b ha hb s).snd (j,i,k,l,m,p)‖ ≤
    ‖HermitianSectionH5.graphMap I g ρ a b ha hb s‖
  exact (PiLp.norm_apply_le _ (j,i,k,l,m,p)).trans (WithLp.norm_snd_le _ _)

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- ONE Euclidean Rellich subsequence for ALL existing ordered fourth jets.
Their values and first derivatives are bounded by actual H5 coordinates. -/
theorem bounded_smooth_fourthJets_subsequence [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    (s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ n, ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb (s n)‖ ≤ B) :
    ∃ (φ : ℕ → ℕ)
      (v : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))) → Lp F 2 (volume : Measure EuStd)),
      StrictMono φ ∧ ∀ ji, Tendsto
        (fun n => (HermitianSectionH4.graphMap I g ρ a b ha hb (s (φ n))).snd ji)
        atTop (𝓝 (v ji)) := by
  classical
  let K (j : J) : Set EuStd := (fun x => toEuclidean (extChartAt I (a j) x)) '' tsupport (ρ j)
  have hK (j : J) : IsCompact (K j) := by
    have hc := (image_extChartAt_compact_subset_target_of_subset (I := I)
      (isClosed_tsupport (ρ j)).isCompact (ha j)).1
    simpa only [K,Set.image_image] using hc.image toEuclidean.continuous
  have hball : ∃ r : ℝ, (⋃ j, K j) ⊆ Metric.ball (0 : EuStd) r :=
    (isCompact_iUnion hK).isBounded.subset_ball (0 : EuStd)
  obtain ⟨r,hr⟩ := hball
  let u (ji : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))))
      (n : ℕ) : EuStd → F :=
    HermitianSectionH4.fourthDerivativeCoordinatesLinear I (a ji.1) (b ji.1)
      (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
      (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
      (EuclideanSpace.single ji.2.2.2.1 1) (EuclideanSpace.single ji.2.2.2.2 1) (toSection I _ (s n))
  have hu (ji) (n) : ContDiff ℝ ∞ (u ji n) :=
    HermitianSectionH5.fourthDerivativeCoordinates_contDiff I (a ji.1) (b ji.1)
      (ρ ji.1).contMDiff (ha ji.1) (hb ji.1) (toSection I _ (s n)) _ _ _ _
  have huc (ji) (n) : HasCompactSupport (u ji n) :=
    ((((chartCoordinates_hasCompactSupport I (a ji.1) (b ji.1) (ha ji.1)
      (toSection I _ (s n))).fderiv_apply ℝ (EuclideanSpace.single ji.2.1 1)).fderiv_apply
        ℝ (EuclideanSpace.single ji.2.2.1 1)).fderiv_apply ℝ (EuclideanSpace.single ji.2.2.2.1 1)).fderiv_apply ℝ (EuclideanSpace.single ji.2.2.2.2 1)
  have hus (ji) (n) : tsupport (u ji n) ⊆ Metric.ball (0 : EuStd) r := by
    have hj := (pushed_tsupport_subset I (a ji.1) (isClosed_tsupport (ρ ji.1)).isCompact
      (ha ji.1) (cutoffCoordinates_tsupport I (b ji.1) (ρ ji.1) (toSection I _ (s n)))).trans
      ((subset_iUnion K ji.1).trans hr)
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single ji.2.2.2.2 1)).trans
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single ji.2.2.2.1 1)).trans
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single ji.2.2.1 1)).trans
        ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single ji.2.1 1)).trans hj)))
  have hvalue (ji) (n) : eLpNorm (u ji n) 2 volume ≤ ENNReal.ofReal B := by
    have hm : MemLp (u ji n) 2 (volume : Measure EuStd) :=
      (hu ji n).continuous.memLp_of_hasCompactSupport (huc ji n)
    have he : hm.toLp (u ji n) = (HermitianSectionH4.graphMap I g ρ a b ha hb (s n)).snd ji := rfl
    rw [← Lp.enorm_toLp hm,← ofReal_norm,he]
    exact ENNReal.ofReal_le_ofReal ((fourthJet_coordinate_norm_le_H5 I g ρ a b ha hb
      (s n) ji.1 ji.2.1 ji.2.2.1 ji.2.2.2.1 ji.2.2.2.2).trans (hs n))
  have hpartial (ji) (n) (k : Fin (Module.finrank ℝ E)) :
      eLpNorm (fun y => fderiv ℝ (u ji n) y (EuclideanSpace.single k 1)) 2 volume ≤ ENNReal.ofReal B := by
    have hm : MemLp (fun y => fderiv ℝ (u ji n) y (EuclideanSpace.single k 1)) 2
        (volume : Measure EuStd) :=
      ((hu ji n).continuous_fderiv (by simp)).clm_apply continuous_const |>.memLp_of_hasCompactSupport
      ((huc ji n).fderiv_apply ℝ (EuclideanSpace.single k 1))
    rw [← Lp.enorm_toLp hm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((fifthJet_coordinate_norm_le_H5 I g ρ a b ha hb
      (s n) ji.1 ji.2.1 ji.2.2.1 ji.2.2.2.1 ji.2.2.2.2 k).trans (hs n))
  have hR : B ≤ (Module.finrank ℝ E + 1 : ℝ) * B := by
    have hd : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    nlinarith
  have hrellich := SmoothFiberRellich.smooth_rellich_Lp_finite Metric.isOpen_ball
    Metric.isBounded_ball u hu huc hus (fun _ => (Module.finrank ℝ E + 1 : ℝ) * B)
    (fun ji n => (hvalue ji n).trans (ENNReal.ofReal_le_ofReal hR))
    (fun ji n => calc
      _ ≤ ∑ _ : Fin (Module.finrank ℝ E), ENNReal.ofReal B :=
        Finset.sum_le_sum (fun k _ => hpartial ji n k)
      _ = ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * B) := by
        simp [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith))
  obtain ⟨φ,v,hφ,hv⟩ := hrellich
  refine ⟨φ,v,hφ,?_⟩
  intro ji
  have he (n) : ((hu ji (φ n)).continuous.memLp_of_hasCompactSupport (huc ji (φ n))).toLp
      (u ji (φ n)) = (HermitianSectionH4.graphMap I g ρ a b ha hb (s (φ n))).snd ji := rfl
  simpa only [he] using hv ji

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
private theorem smooth_H4_norm_le_H3_add_fourthJets
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ +
        ∑ ji, ‖(HermitianSectionH4.graphMap I g ρ a b ha hb s).snd ji‖ := by
  exact scalar_graph_norm_bound _ _ _ (norm_nonneg _)
    (fun _ => norm_nonneg _)
    (HermitianSectionH4.smoothEmbeddingH4_norm_sq I g ρ a b ha hb s)

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Bounded smooth H5 sequences have an actual convergent subsequence in the
UNCHANGED existing H4. Existing H4 Rellich supplies the existing H3 limit; a further
common jet subsequence and the exact H4 graph norm supply H4 convergence. -/
theorem bounded_smooth_h4_subsequence [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    (s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ n, ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb (s n)‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb),
      StrictMono φ ∧ Tendsto
        (fun n => HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb (s (φ n))) atTop (𝓝 v) := by
  have hs1 (n) : ‖HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb (s n)‖ ≤ B := by
    have hh := HermitianSectionH5.toH4_norm_le I g ρ a b ha hb
      (HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb (s n))
    exact hh.trans (hs n)
  have hseq0 := HermitianSectionH4Rellich.bounded_smooth_h3_subsequence
    I g ρ a b ha hb s B hB hs1
  obtain ⟨φ₀,v₀,hφ₀,hv₀⟩ := hseq0
  have hseq1 := bounded_smooth_fourthJets_subsequence I g ρ a b ha hb
    (fun n => s (φ₀ n)) B hB (fun n => hs (φ₀ n))
  obtain ⟨φ₁,w,hφ₁,hw⟩ := hseq1
  let φ := φ₀ ∘ φ₁
  have hL2 : Tendsto (fun n => HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb (s (φ n)))
      atTop (𝓝 v₀) := hv₀.comp hφ₁.tendsto_atTop
  have hc : CauchySeq (fun n => HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb (s (φ n))) := by
    apply FiniteJetConvergence.cauchySeq_of_finite_jet_bound
      (fun n => HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb (s (φ n)))
      (fun n => HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb (s (φ n)))
      (fun ji n => (HermitianSectionH4.graphMap I g ρ a b ha hb (s (φ n))).snd ji)
      1 zero_le_one
    · intro m n
      have hh := smooth_H4_norm_le_H3_add_fourthJets I g ρ a b ha hb (s (φ m) - s (φ n))
      simpa only [one_mul,map_sub,WithLp.sub_snd,PiLp.sub_apply,dist_eq_norm] using hh
    · exact hL2.cauchySeq
    · intro ji
      exact (hw ji).cauchySeq
  have hlimit := cauchySeq_tendsto_of_complete hc
  obtain ⟨v,hv⟩ := hlimit
  exact ⟨φ,v,hφ₀.comp hφ₁,hv⟩

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Smooth density transfers the genuine supported jet result to every bounded
sequence in the literal minimal H5 completion, with existing H4 as target. -/
theorem bounded_h5_subsequence [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    (u : ℕ → HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb)
    (B : ℝ) (hB : 0 ≤ B) (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb),
      StrictMono φ ∧ Tendsto (fun n => HermitianSectionH5.toH4 (F := F) (V := V) I g ρ a b ha hb (u (φ n)))
        atTop (𝓝 v) := by
  exact DenseCompactness.bounded_subsequence_of_dense_map
    (HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb)
    (HermitianSectionH5.denseRange_smoothEmbeddingH5 I g ρ a b ha hb)
    (HermitianSectionH5.toH4 (F := F) (V := V) I g ρ a b ha hb)
    (HermitianSectionH5.toH4_norm_le I g ρ a b ha hb)
    (bounded_smooth_h4_subsequence I g ρ a b ha hb) u B hB hu

private theorem isCompact_closure_of_subsequence {G : Type*} [MetricSpace G] {S : Set G}
    (h : ∀ u : ℕ → G, (∀ n, u n ∈ S) →
      ∃ (φ : ℕ → ℕ) (v : G), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v)) :
    IsCompact (closure S) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  have hex (n : ℕ) : ∃ y ∈ S, dist (u n) y < 1 / ((n : ℝ) + 1) :=
    Metric.mem_closure_iff.mp (hu n) _ (by positivity)
  choose y hy hd using hex
  obtain ⟨φ,v,hφ,hv⟩ := h y hy
  have hdist : Tendsto (fun n => dist (y n) (u n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg)
      (fun n => by simpa only [dist_comm] using (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨v,mem_closure_of_tendsto hv (Eventually.of_forall (fun n => hy (φ n))),φ,hφ,?_⟩
  exact hv.congr_dist (hdist.comp hφ.tendsto_atTop)

private theorem compact_of_bounded_subsequence
    {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y)
    (h : ∀ (u : ℕ → X) (B : ℝ), 0 ≤ B → (∀ n, ‖u n‖ ≤ B) →
      ∃ (φ : ℕ → ℕ) (v : Y), StrictMono φ ∧
        Tendsto (fun n => T (u (φ n))) atTop (𝓝 v)) :
    IsCompactOperator T := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    T.toLinearMap (r := 1) zero_lt_one).mpr
  apply isCompact_closure_of_subsequence
  intro y hy
  choose u hu hEq using hy
  change ∀ n, T (u n) = y n at hEq
  have hub (n : ℕ) : ‖u n‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hu n
  obtain ⟨φ,v,hφ,hv⟩ := h u 1 zero_le_one hub
  refine ⟨φ,v,hφ,?_⟩
  simpa only [Function.comp_def,hEq] using hv

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical projection from literal minimal H5 to the UNCHANGED existing H4
is a compact complex-linear operator. No Dirac or weak regularity premise. -/
theorem isCompactOperator_toH4 [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F] :
    IsCompactOperator (HermitianSectionH5.toH4 (F := F) (V := V) I g ρ a b ha hb) :=
  compact_of_bounded_subsequence
    (HermitianSectionH5.toH4 (F := F) (V := V) I g ρ a b ha hb)
    (bounded_h5_subsequence I g ρ a b ha hb)

end IndexTheory.Index.HermitianSectionH5Rellich

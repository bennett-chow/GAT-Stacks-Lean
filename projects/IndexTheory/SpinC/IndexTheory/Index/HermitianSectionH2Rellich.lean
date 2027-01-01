import IndexTheory.Index.HermitianSectionH2
import IndexTheory.Index.HermitianSectionRellich
import IndexTheory.Index.SpinorSupportedH1Convergence4

/-! Compactness of the literal minimal H2-to-old-H1 projection, by actual
fixed cutoff coordinates and the existing Euclidean finite-family Rellich theorem.
No connection, Dirac estimate or weak-domain characterization is assumed. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.HermitianSectionH2Rellich
open Bundle Filter Function MeasureTheory Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology ENNReal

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

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Every ORIGINAL first-jet coordinate is bounded by the literal H2 norm. -/
theorem firstJet_coordinate_norm_le_H2
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (ji : J × Option (Fin (Module.finrank ℝ E))) :
    ‖(HermitianSectionH1.graphMap I g ρ a b ha hb s).snd ji‖ ≤
      ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  have hh := HermitianSectionH2.toH1_norm_le I g ρ a b ha hb
    (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s)
  rw [HermitianSectionH2.toH1_smoothEmbedding] at hh
  exact (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s ji).trans hh

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Every literal ordered second coordinate is bounded by the same H2 norm. -/
theorem secondJet_coordinate_norm_le_H2
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k : Fin (Module.finrank ℝ E)) :
    ‖HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
      (toSection I _ s)‖ ≤ ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  change ‖(HermitianSectionH2.graphMap I g ρ a b ha hb s).snd (j,(i,k))‖ ≤
    ‖HermitianSectionH2.graphMap I g ρ a b ha hb s‖
  exact (PiLp.norm_apply_le _ (j,(i,k))).trans (WithLp.norm_snd_le _ _)

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- ONE subsequence converges in every original cutoff value and first partial.
All function and derivative bounds come directly from the existing H2 graph. -/
theorem bounded_smooth_chartJets_subsequence [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    (s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ n, ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb (s n)‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : J × Option (Fin (Module.finrank ℝ E)) → Lp F 2 (volume : Measure EuStd)),
      StrictMono φ ∧ ∀ ji, Tendsto
        (fun n => (HermitianSectionH1.graphMap I g ρ a b ha hb (s (φ n))).snd ji)
        atTop (𝓝 (v ji)) := by
  classical
  let K (j : J) : Set EuStd := (fun x => toEuclidean (extChartAt I (a j) x)) '' tsupport (ρ j)
  have hK (j : J) : IsCompact (K j) := by
    have hc := (image_extChartAt_compact_subset_target_of_subset (I := I)
      (isClosed_tsupport (ρ j)).isCompact (ha j)).1
    simpa only [K,Set.image_image] using hc.image toEuclidean.continuous
  obtain ⟨r,hr⟩ := (isCompact_iUnion hK).isBounded.subset_ball (0 : EuStd)
  let u (ji : J × Option (Fin (Module.finrank ℝ E))) (n : ℕ) : EuStd → F :=
    match ji.2 with
    | none => chartCoordinatesLinear I (a ji.1) (b ji.1) (ρ ji.1) (toSection I _ (s n))
    | some i => fun y => fderiv ℝ
        (chartCoordinatesLinear I (a ji.1) (b ji.1) (ρ ji.1) (toSection I _ (s n))) y
        (EuclideanSpace.single i 1)
  have hu (ji) (n) : ContDiff ℝ ∞ (u ji n) := by
    rcases ji with ⟨j,i⟩
    cases i with
    | none => exact chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) _
    | some i =>
      exact HermitianSectionH2.derivativeCoordinates_contDiff I (a j) (b j)
        (ρ j).contMDiff (ha j) (hb j) (toSection I _ (s n)) (EuclideanSpace.single i 1)
  have huc (ji) (n) : HasCompactSupport (u ji n) := by
    rcases ji with ⟨j,i⟩
    cases i with
    | none => exact chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) _
    | some i =>
      exact (chartCoordinates_hasCompactSupport I (a j) (b j) (ha j)
        (toSection I _ (s n))).fderiv_apply ℝ (EuclideanSpace.single i 1)
  have hus (ji) (n) : tsupport (u ji n) ⊆ Metric.ball (0 : EuStd) r := by
    have hj := (pushed_tsupport_subset I (a ji.1) (isClosed_tsupport (ρ ji.1)).isCompact
      (ha ji.1) (cutoffCoordinates_tsupport I (b ji.1) (ρ ji.1) (toSection I _ (s n)))).trans
      ((subset_iUnion K ji.1).trans hr)
    rcases ji with ⟨j,i⟩
    cases i with
    | none => exact hj
    | some i => exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hj
  have hvalue (ji) (n) : eLpNorm (u ji n) 2 volume ≤ ENNReal.ofReal B := by
    have hm : MemLp (u ji n) 2 (volume : Measure EuStd) :=
      (hu ji n).continuous.memLp_of_hasCompactSupport (huc ji n)
    have he : hm.toLp (u ji n) = (HermitianSectionH1.graphMap I g ρ a b ha hb (s n)).snd ji := by
      rcases ji with ⟨j,i⟩
      cases i <;> rfl
    rw [← Lp.enorm_toLp hm,← ofReal_norm,he]
    exact ENNReal.ofReal_le_ofReal ((firstJet_coordinate_norm_le_H2 I g ρ a b ha hb (s n) ji).trans (hs n))
  have hpartial (ji) (n) (k : Fin (Module.finrank ℝ E)) :
      eLpNorm (fun y => fderiv ℝ (u ji n) y (EuclideanSpace.single k 1)) 2 volume ≤ ENNReal.ofReal B := by
    have hm : MemLp (fun y => fderiv ℝ (u ji n) y (EuclideanSpace.single k 1)) 2
        (volume : Measure EuStd) :=
      ((hu ji n).continuous_fderiv (by simp)).clm_apply continuous_const |>.memLp_of_hasCompactSupport
      ((huc ji n).fderiv_apply ℝ (EuclideanSpace.single k 1))
    rw [← Lp.enorm_toLp hm,← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases ji with ⟨j,i⟩
    cases i with
    | none => exact (firstJet_coordinate_norm_le_H2 I g ρ a b ha hb (s n) (j,some k)).trans (hs n)
    | some i => exact (secondJet_coordinate_norm_le_H2 I g ρ a b ha hb (s n) j i k).trans (hs n)
  have hR : B ≤ (Module.finrank ℝ E + 1 : ℝ) * B := by
    have hd : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    nlinarith
  obtain ⟨φ,v,hφ,hv⟩ := SmoothFiberRellich.smooth_rellich_Lp_finite Metric.isOpen_ball
    Metric.isBounded_ball u hu huc hus (fun _ => (Module.finrank ℝ E + 1 : ℝ) * B)
    (fun ji n => (hvalue ji n).trans (ENNReal.ofReal_le_ofReal hR))
    (fun ji n => calc
      _ ≤ ∑ _ : Fin (Module.finrank ℝ E), ENNReal.ofReal B :=
        Finset.sum_le_sum (fun k _ => hpartial ji n k)
      _ = ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * B) := by
        simp [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith))
  refine ⟨φ,v,hφ,?_⟩
  intro ji
  have he (n) : ((hu ji (φ n)).continuous.memLp_of_hasCompactSupport (huc ji (φ n))).toLp
      (u ji (φ n)) = (HermitianSectionH1.graphMap I g ρ a b ha hb (s (φ n))).snd ji := by
    rcases ji with ⟨j,i⟩
    cases i <;> rfl
  simpa only [he] using hv ji


omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The literal OLD H1 norm is bounded by its original L2 component and all
actual finite chart values/first derivatives. -/
theorem smoothEmbeddingH1_norm_le_L2_add_chartJets
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ ‖s‖ +
      ∑ ji, ‖(HermitianSectionH1.graphMap I g ρ a b ha hb s).snd ji‖ := by
  have hsq := HermitianSectionH1.smoothEmbeddingH1_norm_sq I g ρ a b ha hb s
  have hsum : 0 ≤ ∑ ji, ‖(HermitianSectionH1.graphMap I g ρ a b ha hb s).snd ji‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hss := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (fun ji _ => norm_nonneg ((HermitianSectionH1.graphMap I g ρ a b ha hb s).snd ji))
  nlinarith [norm_nonneg s,norm_nonneg (HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s),
    mul_nonneg (norm_nonneg s) hsum]

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Bounded smooth H2 sequences have an actual convergent subsequence in the
UNCHANGED old H1. Existing H1 Rellich supplies the original L2 limit; a further
common jet subsequence and the exact old H1 graph norm supply H1 convergence. -/
theorem bounded_smooth_h1_subsequence [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    (s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ n, ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb (s n)‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hb),
      StrictMono φ ∧ Tendsto
        (fun n => HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb (s (φ n))) atTop (𝓝 v) := by
  have hs1 (n) : ‖HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb (s n)‖ ≤ B := by
    have hh := HermitianSectionH2.toH1_norm_le I g ρ a b ha hb
      (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb (s n))
    rw [HermitianSectionH2.toH1_smoothEmbedding] at hh
    exact hh.trans (hs n)
  obtain ⟨φ₀,v₀,hφ₀,hv₀⟩ := HermitianSectionRellich.bounded_smooth_global_subsequence
    I g ρ a b ha hb s B hB hs1
  obtain ⟨φ₁,w,hφ₁,hw⟩ := bounded_smooth_chartJets_subsequence I g ρ a b ha hb
    (fun n => s (φ₀ n)) B hB (fun n => hs (φ₀ n))
  let φ := φ₀ ∘ φ₁
  have hL2 : Tendsto (fun n => smoothEmbedding I (riemannianVolumeMeasure I M g) (s (φ n)))
      atTop (𝓝 v₀) := hv₀.comp hφ₁.tendsto_atTop
  have hc : CauchySeq (fun n => HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb (s (φ n))) := by
    apply FiniteJetConvergence.cauchySeq_of_finite_jet_bound
      (fun n => HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb (s (φ n)))
      (fun n => smoothEmbedding I (riemannianVolumeMeasure I M g) (s (φ n)))
      (fun ji n => (HermitianSectionH1.graphMap I g ρ a b ha hb (s (φ n))).snd ji)
      1 zero_le_one
    · intro m n
      have hh := smoothEmbeddingH1_norm_le_L2_add_chartJets I g ρ a b ha hb (s (φ m) - s (φ n))
      rw [← (smoothEmbedding I (riemannianVolumeMeasure I M g)).norm_map] at hh
      simpa only [one_mul,map_sub,WithLp.sub_snd,PiLp.sub_apply,dist_eq_norm] using hh
    · exact hL2.cauchySeq
    · intro ji
      exact (hw ji).cauchySeq
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨φ,v,hφ₀.comp hφ₁,hv⟩

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Smooth density transfers the genuine supported jet result to every bounded
sequence in the literal minimal H2 completion, with old H1 as target. -/
theorem bounded_h2_subsequence [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    (u : ℕ → HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb)
    (B : ℝ) (hB : 0 ≤ B) (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hb),
      StrictMono φ ∧ Tendsto (fun n => HermitianSectionH2.toH1 I g ρ a b ha hb (u (φ n)))
        atTop (𝓝 v) := by
  have hex (n : ℕ) : ∃ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      dist (u n) (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s) < 1 / ((n : ℝ) + 1) :=
    (HermitianSectionH2.denseRange_smoothEmbeddingH2 I g ρ a b ha hb).exists_dist_lt (u n) (by positivity)
  choose s hs using hex
  have hss (n : ℕ) : ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb (s n)‖ ≤ B + 1 := by
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hd : dist (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb (s n)) (u n) ≤ 1 := by
      rw [dist_comm]
      exact (hs n).le.trans hn
    exact (norm_le_norm_add_const_of_dist_le hd).trans (add_le_add_left (hu n) 1)
  obtain ⟨φ,v,hφ,hv⟩ := bounded_smooth_h1_subsequence I g ρ a b ha hb s (B+1) (by positivity) hss
  have hd (n : ℕ) : dist (HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb (s n))
      (HermitianSectionH2.toH1 I g ρ a b ha hb (u n)) ≤ 1 / ((n : ℝ) + 1) := by
    rw [← HermitianSectionH2.toH1_smoothEmbedding I g ρ a b ha hb,dist_eq_norm,← map_sub]
    apply (HermitianSectionH2.toH1_norm_le I g ρ a b ha hb _).trans
    calc
      _ = dist (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb (s n)) (u n) :=
        (dist_eq_norm _ _).symm
      _ = dist (u n) (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb (s n)) := dist_comm _ _
      _ ≤ _ := (hs n).le
  have ht : Tendsto (fun n => dist (HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb (s n))
      (HermitianSectionH2.toH1 I g ρ a b ha hb (u n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hd tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨φ,v,hφ,hv.congr_dist (ht.comp hφ.tendsto_atTop)⟩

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

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical projection from literal minimal H2 to the UNCHANGED old H1
is a compact complex-linear operator. No Dirac or weak regularity premise. -/
theorem isCompactOperator_toH1 [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F] :
    IsCompactOperator (HermitianSectionH2.toH1 (F := F) (V := V) I g ρ a b ha hb) := by
  let : NormedAddCommGroup (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
  let : InnerProductSpace ℂ (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) :=
    HermitianSectionH2.h2InnerProductSpace I g ρ a b ha hb
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (HermitianSectionH2.toH1 (F := F) (V := V) I g ρ a b ha hb).toLinearMap (r := 1) zero_lt_one).mpr
  apply isCompact_closure_of_subsequence
  intro y hy
  choose u hu hEq using hy
  change ∀ n, HermitianSectionH2.toH1 I g ρ a b ha hb (u n) = y n at hEq
  have hub (n : ℕ) : ‖u n‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu n
  obtain ⟨φ,v,hφ,hv⟩ := bounded_h2_subsequence I g ρ a b ha hb u 1 zero_le_one hub
  refine ⟨φ,v,hφ,?_⟩
  simpa only [Function.comp_def,hEq] using hv

end IndexTheory.Index.HermitianSectionH2Rellich

import IndexTheory.Index.HermitianSectionH1
import IndexTheory.Index.HermitianSectionChartReconstruction
import IndexTheory.Index.SmoothFiberRellich
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rellich compactness for the actual Hermitian-section H1 completion

The actual finite subordinate partition and Hilbert graph norm bound all
Euclidean chart values and first partial derivatives. Supported smooth Rellich
produces one common chart subsequence. Uniform reverse reconstruction yields
convergence in the original global L2 completion. Explicit smooth approximation
then gives compactness of the actual H1 inclusion.

The result retains the original bundle, fiber norm, Riemannian measure, H1 graph
completion and L2 completion. It assumes positive model dimension (in particular,
dimension four) and finite-dimensional underlying real fibers. It assumes no
elliptic estimate, Dirac bound or alternative measurable-section reconstruction.
-/

set_option maxHeartbeats 2000000
noncomputable section
namespace IndexTheory.Index.HermitianSectionRellich
open Bundle Filter Function MeasureTheory Set
open IndexTheory.Index HermitianSectionChartL2 HermitianSectionL2 HermitianSectionH1
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology ENNReal

/-- Fixed lower bounds by finitely many actual linear coordinates transfer
coordinate convergence to a Cauchy sequence in the original norm. -/
private theorem cauchySeq_of_finite_coordinates {𝕜 G W J : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [Fintype J]
    (T : J → G →L[𝕜] W) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hb : ∀ x, ‖x‖ ≤ ∑ j, C j * ‖T j x‖)
    (u : ℕ → G) (v : J → W)
    (ht : ∀ j, Tendsto (fun n => T j (u n)) atTop (𝓝 (v j))) : CauchySeq u := by
  let e (n : ℕ) := ∑ j, C j * ‖T j (u n) - v j‖
  have he' (j : J) : Tendsto (fun n => C j * ‖T j (u n) - v j‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := C j)).mul ((ht j).sub (tendsto_const_nhds (x := v j))).norm
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => he' j)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp he).2 (ε / 2) (by positivity))
  refine ⟨N, fun n hn m hm => ?_⟩
  calc
    dist (u n) (u m) = ‖u n - u m‖ := dist_eq_norm _ _
    _ ≤ ∑ j, C j * ‖T j (u n - u m)‖ := hb _
    _ ≤ e n + e m := by
      simp only [e, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [map_sub, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hC j)
      calc
        _ ≤ ‖T j (u n) - v j‖ + ‖v j - T j (u m)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = _ := by rw [norm_sub_rev (v j) (T j (u m))]
    _ < ε := by linarith [hN n hn, hN m hm]

/-- Sequential relative compactness implies compactness of the actual
closure. Approximation of closure points is proved explicitly. -/
private theorem isCompact_closure_of_subsequence {G : Type*} [MetricSpace G] {S : Set G}
    (h : ∀ u : ℕ → G, (∀ n, u n ∈ S) →
      ∃ (φ : ℕ → ℕ) (v : G), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v)) :
    IsCompact (closure S) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  have hex (n : ℕ) : ∃ y ∈ S, dist (u n) y < 1 / ((n : ℝ) + 1) :=
    Metric.mem_closure_iff.mp (hu n) _ (by positivity)
  choose y hy hd using hex
  obtain ⟨φ, v, hφ, hv⟩ := h y hy
  have hdist : Tendsto (fun n => dist (y n) (u n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg)
      (fun n => by simpa only [dist_comm] using (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨v, mem_closure_of_tendsto hv (Eventually.of_forall (fun n => hy (φ n))), φ, hφ, ?_⟩
  exact hv.congr_dist (hdist.comp hφ.tendsto_atTop)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [I.Boundaryless]
  [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

/-- All actual chart values and first derivatives are bounded by the SAME
actual H1 graph norm, using its genuine Hilbert product projections. -/
theorem graph_coordinate_norm_le (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J × Option (Fin (Module.finrank ℝ E))) :
    ‖(graphMap I g ρ a b ha hb s).snd j‖ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
  (PiLp.norm_apply_le _ j).trans (WithLp.norm_snd_le _ _)

/-- Actual bounded smooth H1 sections admit ONE subsequence converging in
all actual Euclidean cutoff L2 carriers. -/
theorem bounded_smooth_chart_subsequence [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    (s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (B : ℝ) (hB : 0 ≤ B) (hs : ∀ n, ‖smoothEmbeddingH1 I g ρ a b ha hb (s n)‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : J → Lp F 2 (volume : Measure EuStd)), StrictMono φ ∧
      ∀ j, Tendsto (fun n => smoothChartL2 I g (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (s (φ n))) atTop (𝓝 (v j)) := by
  classical
  let K (j : J) : Set EuStd :=
    (fun x => toEuclidean (extChartAt I (a j) x)) '' tsupport (ρ j)
  have hK (j : J) : IsCompact (K j) := by
    have hc := (image_extChartAt_compact_subset_target_of_subset (I := I)
      (isClosed_tsupport (ρ j)).isCompact (ha j)).1
    simpa only [K, Set.image_image] using hc.image toEuclidean.continuous
  obtain ⟨r, hr⟩ := (isCompact_iUnion hK).isBounded.subset_ball (0 : EuStd)
  let u (j : J) (n : ℕ) := chartCoordinatesLinear I (a j) (b j) (ρ j)
    (toSection I (riemannianVolumeMeasure I M g) (s n))
  have hu (j : J) (n : ℕ) : ContDiff ℝ ∞ (u j n) :=
    chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) _
  have huc (j : J) (n : ℕ) : HasCompactSupport (u j n) :=
    chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) _
  have hus (j : J) (n : ℕ) : tsupport (u j n) ⊆ Metric.ball (0 : EuStd) r := by
    apply Subset.trans _ hr
    exact (pushed_tsupport_subset I (a j) (isClosed_tsupport (ρ j)).isCompact (ha j)
      (cutoffCoordinates_tsupport I (b j) (ρ j) _)).trans (subset_iUnion K j)
  have hval (j : J) (n : ℕ) : eLpNorm (u j n) 2 volume ≤ ENNReal.ofReal B := by
    have hh := (graph_coordinate_norm_le I g ρ a b ha hb (s n) (j, none)).trans (hs n)
    have hm := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I (riemannianVolumeMeasure I M g) (s n))
    rw [← Lp.enorm_toLp hm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hh
  have hder (j : J) (n : ℕ) (i : Fin (Module.finrank ℝ E)) :
      eLpNorm (fun x => fderiv ℝ (u j n) x (EuclideanSpace.single i 1)) 2 volume ≤
        ENNReal.ofReal B := by
    have hh := (graph_coordinate_norm_le I g ρ a b ha hb (s n) (j, some i)).trans (hs n)
    have hm := chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I (riemannianVolumeMeasure I M g) (s n)) (EuclideanSpace.single i 1)
    rw [← Lp.enorm_toLp hm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hh
  have hR : B ≤ (Module.finrank ℝ E + 1 : ℝ) * B := by
    have hd : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    nlinarith
  apply SmoothFiberRellich.smooth_rellich_Lp_finite Metric.isOpen_ball Metric.isBounded_ball
    u hu huc hus (fun _ => (Module.finrank ℝ E + 1 : ℝ) * B)
    (fun j n => (hval j n).trans (ENNReal.ofReal_le_ofReal hR))
  intro j n
  calc
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), ENNReal.ofReal B :=
      Finset.sum_le_sum (fun i _ => hder j n i)
    _ = ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * B) := by
      simp [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)


/-- The finite-chart limits force convergence in the SAME original global
L2 completion, using the proved uniform reconstruction inequality. -/
theorem bounded_smooth_global_subsequence [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    (s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (B : ℝ) (hB : 0 ≤ B) (hs : ∀ n, ‖smoothEmbeddingH1 I g ρ a b ha hb (s n)‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)),
      StrictMono φ ∧ Tendsto (fun n => smoothEmbedding I (riemannianVolumeMeasure I M g)
        (s (φ n))) atTop (𝓝 v) := by
  obtain ⟨φ, w, hφ, ht⟩ := bounded_smooth_chart_subsequence I g ρ a b ha hb s B hB hs
  obtain ⟨C, hC, hrec⟩ := HermitianSectionChartReconstruction.exists_norm_le_sum_chart I g ρ a b ha hb
  have hc : CauchySeq (fun n => smoothEmbedding I (riemannianVolumeMeasure I M g) (s (φ n))) := by
    apply cauchySeq_of_finite_coordinates
      (fun j => chartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)) C (fun j => (hC j).le)
      hrec _ w
    intro j
    simpa only [chartL2_smoothEmbedding] using ht j
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨φ, v, hφ, hv⟩

/-- Rellich on the actual completed H1 carrier. Smooth density and the
proved norm-one L2 inclusion transfer the supported smooth result. -/
theorem bounded_h1_subsequence [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    (u : ℕ → H1 (F := F) (V := V) I g ρ a b ha hb)
    (B : ℝ) (hB : 0 ≤ B) (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)),
      StrictMono φ ∧ Tendsto (fun n => inclusion I g ρ a b ha hb (u (φ n))) atTop (𝓝 v) := by
  have hex (n : ℕ) : ∃ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      dist (u n) (smoothEmbeddingH1 I g ρ a b ha hb s) < 1 / ((n : ℝ) + 1) :=
    (denseRange_smoothEmbeddingH1 I g ρ a b ha hb).exists_dist_lt (u n) (by positivity)
  choose s hs using hex
  have hss (n : ℕ) : ‖smoothEmbeddingH1 I g ρ a b ha hb (s n)‖ ≤ B + 1 := by
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hd : dist (smoothEmbeddingH1 I g ρ a b ha hb (s n)) (u n) ≤ 1 := by
      rw [dist_comm]
      exact (hs n).le.trans hn
    exact (norm_le_norm_add_const_of_dist_le hd).trans (add_le_add_left (hu n) 1)
  obtain ⟨φ, v, hφ, hv⟩ := bounded_smooth_global_subsequence I g ρ a b ha hb s (B + 1)
    (by positivity) hss
  have hd (n : ℕ) : dist (smoothEmbedding I (riemannianVolumeMeasure I M g) (s n))
      (inclusion I g ρ a b ha hb (u n)) ≤ 1 / ((n : ℝ) + 1) := by
    rw [← inclusion_smoothEmbedding I g ρ a b ha hb, dist_eq_norm, ← map_sub]
    apply (inclusion_norm_le I g ρ a b ha hb _).trans
    rw [← dist_eq_norm, dist_comm]
    exact (hs n).le
  have ht : Tendsto (fun n => dist (smoothEmbedding I (riemannianVolumeMeasure I M g) (s n))
      (inclusion I g ρ a b ha hb (u n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hd tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨φ, v, hφ, hv.congr_dist (ht.comp hφ.tendsto_atTop)⟩

/-- The actual faithful dense original-bundle H1 inclusion is a compact
complex-linear operator. No elliptic estimate or Dirac bound is assumed. -/
theorem isCompactOperator_inclusion [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F] :
    IsCompactOperator (inclusion (F := F) (V := V) I g ρ a b ha hb) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (inclusion (F := F) (V := V) I g ρ a b ha hb).toLinearMap (r := 1) zero_lt_one).mpr
  apply isCompact_closure_of_subsequence
  intro y hy
  choose u hu hEq using hy
  change ∀ n, inclusion I g ρ a b ha hb (u n) = y n at hEq
  have hub (n : ℕ) : ‖u n‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu n
  obtain ⟨φ, v, hφ, hv⟩ := bounded_h1_subsequence I g ρ a b ha hb u 1 zero_le_one hub
  refine ⟨φ, v, hφ, ?_⟩
  simpa only [Function.comp_def, hEq] using hv

end IndexTheory.Index.HermitianSectionRellich

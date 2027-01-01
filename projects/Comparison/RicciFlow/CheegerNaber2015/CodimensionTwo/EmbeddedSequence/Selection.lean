import RicciFlow.CheegerNaber2015.CodimensionTwo.CalibratedChart.EmbeddedDisk
import RicciFlow.CheegerNaber2015.CodimensionTwo.DiskEstimates.Distances

/-! Solutions on one strict subsequence of the original prescribed embeddings. -/
noncomputable section
open Set Metric Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {n : ℕ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {Φ : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) (M i) ∞}

structure IsDiskReplacementSequence (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (Φ : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) (M i) ∞) (σ : ℕ → ℕ)
    (w : ∀ i, Fin n → M (σ i) → ℝ) (v : ℕ → Fin n → Euc n → ℝ) : Prop where
  strictMono : StrictMono σ
  source : ∀ i, ball 0 (4 / 3 : ℝ) ⊆ (Φ (σ i)).source
  elliptic : ∀ i, HarmonicRadius.IsUniformlyEllipticOn (g (σ i)) (Φ (σ i))
    (ball 0 (131 / 100 : ℝ)) (99 / 100) (101 / 100)
  smooth : ∀ i j, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (w i j) (Φ (σ i) '' ball 0 (4 / 3 : ℝ))
  coordinate_continuous : ∀ i j, ContinuousOn (v i j) (closedBall 0 (131 / 100 : ℝ))
  bound : ∀ i j, ∀ z ∈ closedBall 0 (131 / 100 : ℝ), |v i j z| ≤ 131 / 100
  agrees : ∀ i j, ∀ z ∈ closedBall 0 (129 / 100 : ℝ), w i j (Φ (σ i) z) = v i j z
  harmonic : ∀ i j, ∀ z ∈ closedBall 0 (129 / 100 : ℝ),
    laplacian (LeviCivita (g (σ i))) (g (σ i)) (w i j) (Φ (σ i) z) = 0
  residual : ∀ j, Tendsto (fun i => eLpNorm (fun z => v i j z - z j) 2
    (volume.restrict (ball 0 (131 / 100 : ℝ)))) atTop (𝓝 0)

theorem exists_diskReplacementSequence (hn : 2 ≤ n)
    (hs : ∀ i, ball 0 (4 / 3 : ℝ) ⊆ (Φ i).source)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hg : ∀ i, ∀ z ∈ ball 0 (131 / 100 : ℝ), ∀ a b,
      |pullbackMetricCoefficients (g i) (Φ i) z a b - ⟪a, b⟫| ≤ η i * ‖a‖ * ‖b‖) :
    ∃ σ w v, IsDiskReplacementSequence g Φ σ w v := by
  obtain ⟨C,hC,H⟩ := exists_harmonic_replacements_in_embedded_disk (I := 𝓡 n) hn
    (by norm_num : 0 < (131 / 100 : ℝ)) (by norm_num : (129 / 100 : ℝ) < 131 / 100)
    (by norm_num : (131 / 100 : ℝ) < 4 / 3)
  let ε (i : ℕ) := (1 / ((i : ℝ) + 1)) / 2
  have hε (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  have hεb (i : ℕ) : ε i ≤ 1 / 2 := by
    change (1 / ((i : ℝ) + 1)) / 2 ≤ 1 / 2
    gcongr
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg i (α := ℝ)]
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  choose δ hδ hD using fun i => H (ε i) (hε i) (hεb i)
  choose N hN using fun i => eventually_atTop.mp (hη.eventually_lt_const
    (lt_min (hδ i) (by norm_num : (0:ℝ) < 1 / 1000)))
  let σ : ℕ → ℕ := Nat.rec (N 0) (fun i j => max (j+1) (N (i+1)))
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun i =>
    (Nat.lt_succ_self _).trans_le (le_max_left ..)
  have hNs (i : ℕ) : N i ≤ σ i := by cases i <;> first | exact le_rfl | exact le_max_right .. 
  have herr (i : ℕ) := hN i (σ i) (hNs i)
  have hmet (i : ℕ) (e : ℝ) (he : η (σ i) ≤ e) z (hz : z ∈ ball 0 (131 / 100 : ℝ))
      (a b : Euc n) : |pullbackMetricCoefficients (g (σ i)) (Φ (σ i)) z a b - ⟪a, b⟫| ≤
        e * ‖a‖ * ‖b‖ :=
    (hg _ z hz a b).trans (by gcongr)
  choose w v hw _ hc _ hb ha _ hsmall using fun i =>
    hD i (g (σ i)) (Φ (σ i)) (hs _) (hmet i (δ i) (le_of_lt (lt_min_iff.mp (herr i)).1))
  refine ⟨σ,w,v,hσ,fun i => hs _,fun i => ?_,hw,hc,hb,fun i j z hz => (ha i j z hz).1,
    fun i j z hz => (ha i j z hz).2,fun j => ?_⟩
  · exact ellipticOn_of_embedded_disk_error (by norm_num) (by norm_num)
      (by norm_num : (99 / 100 : ℝ)^2 ≤ 1 - 1 / 1000) 
      (by norm_num : 1 + (1 / 1000 : ℝ) ≤ (101 / 100)^2)
      (hmet i _ (le_of_lt (lt_min_iff.mp (herr i)).2))
  · have hreal : Tendsto (fun i => (eLpNorm (fun z => v i j z - z j) 2
        (volume.restrict (ball 0 (131 / 100 : ℝ)))).toReal) atTop (𝓝 0) :=
      squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun i => hsmall i j)
        (by simpa using (hε0.const_mul C))
    have hfin (i : ℕ) : MemLp (fun z => v i j z - z j) 2
        (volume.restrict (ball 0 (131 / 100 : ℝ))) := by
      let R : ℝ := 131 / 100
      let : IsFiniteMeasure (volume.restrict (ball (0 : Euc n) R)) :=
        isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      have hm : ContinuousOn (fun z => v i j z - z j) (ball 0 R) :=
        ((hc i j).sub (PiLp.continuous_apply 2 _ j).continuousOn).mono
        (ball_subset_closedBall (x := (0 : Euc n)) (ε := R))
      apply MemLp.of_bound (hm.aestronglyMeasurable isOpen_ball.measurableSet) (2 * R)
      filter_upwards [ae_restrict_mem (μ := volume) isOpen_ball.measurableSet] with z hz
      have hcoord := (PiLp.norm_apply_le (p := 2) z j).trans (mem_ball_zero_iff.mp hz).le
      have habs := norm_sub_le (v i j z) (z j)
      change ‖v i j z - z j‖ ≤ 2 * R
      rw [two_mul]
      exact habs.trans (add_le_add (hb i j z (ball_subset_closedBall hz)) hcoord)
    simpa only [Function.comp_def, ENNReal.ofReal_toReal (hfin _).eLpNorm_ne_top,
      ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal

end DifferentialGeometry

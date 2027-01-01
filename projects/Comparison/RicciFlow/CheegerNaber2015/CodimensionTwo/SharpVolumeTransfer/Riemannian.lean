import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.Geodesic
import RicciFlow.CheegerNaber2015.CodimensionTwo.SharpVolumeTransfer.Limit
import RicciFlow.CheegerNaber2015.CodimensionTwo.SharpVolumeTransfer.SharpDensity
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.BishopSandwich

/-! Exact lower volume transfer from complete Riemannian sources to a smooth limit. -/
noncomputable section
open Manifold Set Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private theorem intrinsic_ball_eq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M) (x : M) (r : ℝ) :
    letI := Manifold.metrizableSpace (𝓡 n) M
    letI := g.toPseudoMetricSpace
    riemannianBallOf g x r = ball x r := by
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  ext y; change edist x y < ENNReal.ofReal r ↔ dist y x < r
  rw [edist_comm, edist_lt_ofReal]

private theorem small_ball_upper_of_ricci_deficit
    {n : ℕ} (hn : 0 < n) (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ d : ℝ, 0 < d → ∀ᶠ i in atTop, RicciBoundedBelow (g i) ((n - 1 : ℕ) * (-d)))
    {C : ℝ} (hC : euclideanUnitBallVolume n < C) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∀ᶠ i in atTop, ∀ z : M i, riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) z r) ≤ ENNReal.ofReal (C * r ^ n) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let unitVol := euclideanUnitBallVolume n
  let A (d : ℝ) := unitVol * Real.exp (Real.sqrt d * (n - 1 : ℕ))
  have hA : Tendsto A (𝓝[>] 0) (𝓝 unitVol) := by
    have hh : Continuous A := by dsimp [A]; fun_prop
    simpa only [A, Real.sqrt_zero, zero_mul, Real.exp_zero, mul_one] using
      (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨d, hd, hAC⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (hA.eventually_lt_const hC)).exists
  filter_upwards [hRic d hd] with i hi
  intro z
  have hu := (riemannianBallOf_volume_model_comparison (g i) (hg i) (-d)
    (by simpa only [finrank_euclideanSpace_fin] using hi) z hr le_rfl
    (fun hp => (not_lt_of_ge (neg_nonpos.mpr hd.le) hp).elim)).2
  rw [finrank_euclideanSpace_fin] at hu
  apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
  have hh := modelVolume_neg_le_euclidean_mul_exp n hd.le le_rfl hr.le
  rw [modelVolume_zero n r hn] at hh
  calc
    _ ≤ _ := hh
    _ ≤ unitVol * r ^ n * Real.exp (Real.sqrt d * (n - 1 : ℕ)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (mul_nonneg (euclideanUnitBallVolume_pos n).le (pow_nonneg hr.le _))
      exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hr1
    _ = A d * r ^ n := by dsimp only [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAC.le (pow_nonneg hr.le _)

/-- Riemannian volumes with a limiting source coefficient v transfer to every basepoint
ball of a complete smooth Ricci-nonnegative n-dimensional pointed limit with no loss. -/
theorem sharp_volume_lower_of_riemannian_pointed_limit
    {n : ℕ} (hn : 0 < n) (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) (hRic : ∀ d : ℝ, 0 < d → ∀ᶠ i in atTop,
      RicciBoundedBelow (g i) ((n - 1 : ℕ) * (-d)))
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Euc n) Y] [IsManifold (𝓡 n) ∞ Y]
    [T2Space Y] [T2Space (TangentBundle (𝓡 n) Y)] [SigmaCompactSpace Y] [ConnectedSpace Y]
    (G : SmoothRiemannianMetric (𝓡 n) Y) (hG : RiemannianMetricComplete G)
    (hRicY : RicciBoundedBelow G 0) (b : Y) (v : ℝ) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI := Manifold.metrizableSpace (𝓡 n) Y
    letI := G.toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    TendstoPointedGromovHausdorff M p b →
    (∀ r : ℝ, 0 < r → Tendsto (fun i => (riemannianVolumeMeasure (𝓡 n) (M i) (g i)).real
      (riemannianBallOf (g i) (p i) r)) atTop (𝓝 (v * r ^ n))) →
    ∀ r : ℝ, 0 < r → ENNReal.ofReal (v * r ^ n) ≤
      riemannianVolumeMeasure (𝓡 n) Y G (riemannianBallOf G b r) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let := Manifold.metrizableSpace (𝓡 n) Y
  let := G.toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let : ProperSpace Y := hG.properSpace_toPseudoMetricSpace
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let μ (i : ℕ) := riemannianVolumeMeasure (𝓡 n) (M i) (g i)
  let ν := riemannianVolumeMeasure (𝓡 n) Y G
  let : ∀ i, SigmaFinite (μ i) := fun i => riemannianVolumeMeasure_sigmaFinite (g i)
  let : SigmaFinite ν := riemannianVolumeMeasure_sigmaFinite G
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts G
  intro hlim hvol r hr
  rw [intrinsic_ball_eq G]
  apply hlim.sharp_ball_volume_lower μ ν (euclideanUnitBallVolume_pos n) _ _ _ hr
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall b r).measure_lt_top).ne
  · simpa only [intrinsic_ball_eq] using hvol
  · intro C hC s hs hs1
    simpa only [μ, intrinsic_ball_eq] using
      small_ball_upper_of_ricci_deficit hn M g hg hRic hC hs hs1
  · intro T hT c hc hc'
    obtain ⟨ρ, hρ, hl⟩ := exists_uniform_small_ball_volume_lower_of_lt_euclidean G hG hRicY
      (isCompact_closedBall b T) hc (by simpa only [finrank_euclideanSpace_fin] using hc')
    exact ⟨ρ, hρ, fun y hy s hs hsρ => by
      simpa only [intrinsic_ball_eq, finrank_euclideanSpace_fin] using
        hl y (ball_subset_closedBall hy) s hs hsρ⟩

end DifferentialGeometry

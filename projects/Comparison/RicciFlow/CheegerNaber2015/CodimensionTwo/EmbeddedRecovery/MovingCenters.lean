import RicciFlow.CheegerNaber2015.CodimensionTwo.EmbeddedRecovery.Capture
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicJets.MovingCharts

/-! Euclidean jets at arbitrary moving centers in the original inner comparison disk. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))] {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {p : ∀ i, M i}
  {Φ : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) (M i) ∞}
  {w : ∀ i, Fin n → M i → ℝ} {v : ℕ → Fin n → Euc n → ℝ} {W : TwoBallComparisons g p}

theorem exists_subseq_flat_jets_in_embedded_disk (H : IsDiskReplacementSequence g Φ id w v)
    (T : IsTrackedDisk g p Φ W) (hc : ∀ i, RiemannianMetricComplete (g i))
    (hl : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ η i)
    {b : ℝ} (hb : 0 < b) (z : ℕ → Euc n) (hz : ∀ i, z i ∈ closedBall 0 (11 / 10 : ℝ))
    (hcharts : ∀ i, HasEllipticChart (g i) (1 / 2) 2 (Φ i (z i)) b) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ j k, Tendsto (fun i => (g (τ i)).inner (Φ (τ i) (z (τ i)))
        (gradFun (g (τ i)) (w (τ i) j) (Φ (τ i) (z (τ i))))
        (gradFun (g (τ i)) (w (τ i) k) (Φ (τ i) (z (τ i))))) atTop (𝓝 (if j = k then 1 else 0))) ∧
      ∀ j, Tendsto (fun i => normSq0S (g (τ i)) (Φ (τ i) (z (τ i))) 2
        (hessTensorAt (g (τ i)) (w (τ i) j) (Φ (τ i) (z (τ i))))) atTop (𝓝 0) := by
  let r : ℝ := min b (1 / 1000)
  have hr : 0 < r := lt_min hb (by norm_num)
  have hr' : r ≤ 1 / 1000 := min_le_right .. 
  choose ψ hψ using hcharts
  have hh i := (hψ i).mono hr (min_le_left ..)
  have hcap (i : ℕ) : ψ i '' ball 0 r ⊆ Φ i '' ball 0 (6 / 5 : ℝ) :=
    image_small_chart_in_embedded_disk (H.source i) (H.elliptic i) (hz i) hr' (hh i)
  have hval (i : ℕ) {y : Euc n} (hy : y ∈ ball 0 r) :
      ∃ x ∈ ball 0 (6 / 5 : ℝ), Φ i x = ψ i y := hcap i ⟨y,hy,rfl⟩
  have hdist (i : ℕ) {y : Euc n} (hy : y ∈ ball 0 r) :
      (riemannianEDistOf (g i) (ψ i y) (p i)).toReal ≤ 2 := by
    obtain ⟨x,hx,hxy⟩ := hval i hy
    rw [← hxy]
    exact (T.image i x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx))).le
  have ha {x : Euc n} (hx : x ∈ ball 0 (6 / 5 : ℝ)) : x ∈ closedBall 0 (129 / 100 : ℝ) :=
    ball_subset_closedBall (ball_subset_ball (by norm_num) hx)
  obtain ⟨A,_,hA⟩ := H.interior_gradient hc hl
  apply exists_flat_jets_on_moving_charts (hr'.trans (by norm_num)) hh hη
    (fun i y => hRic i (ψ i y)) w
    (fun i j => (H.smooth i j).mono ((hcap i).trans (image_mono (ball_subset_ball (by norm_num)))))
    ?_ (V := 131 / 100) (A := A) ?_ ?_ W.map W.bounded W.error_zero
    (fun i x hx y hy => W.distortion i _ (hdist i hx) _ (hdist i hy)) ?_
  · rintro i j _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hxy⟩ := hval i hy
    rw [← hxy]
    exact H.harmonic i j x (ha hx)
  · intro i j y hy
    obtain ⟨x,hx,hxy⟩ := hval i hy
    have hvalx : w i j (Φ i x) = v i j x := H.agrees i j x (ha hx)
    rw [← hxy,hvalx]
    exact H.bound i j x (closedBall_subset_closedBall (by norm_num) (ha hx))
  · intro i j y hy
    obtain ⟨x,hx,hxy⟩ := hval i hy
    rw [← hxy]
    exact hA i j x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx))
  · intro j ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (H.uniform hc hl j) (ε/2) (half_pos hε),
      Metric.tendstoUniformlyOn_iff.mp T.tracks (ε/2) (half_pos hε)] with i hi hi'
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hval i hy
    rw [← hxy]
    have hv := hi x (ball_subset_closedBall hx)
    have hW := hi' x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx))
    change dist (x j) (w i j (Φ i x)) < ε/2 at hv
    change dist x (W.map i (Φ i x)) < ε/2 at hW
    have hcoord := PiLp.dist_apply_le x (W.map i (Φ i x)) j
    rw [dist_comm] at hv
    exact (dist_triangle _ (x j) _).trans_lt (by linarith)

end DifferentialGeometry.HarmonicRadius

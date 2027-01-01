import RicciFlow.CheegerNaber2015.CodimensionTwo.EmbeddedSequence.Uniform
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanCover.Comparisons

/-! Small original harmonic charts stay inside the Euclidean comparison disk. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

theorem HarmonicRadius.image_small_chart_in_embedded_disk {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) M ∞}
    (hsrc : ball 0 (4 / 3 : ℝ) ⊆ Φ.source)
    (hE : IsUniformlyEllipticOn g Φ (ball 0 (131 / 100 : ℝ)) (99 / 100) (101 / 100))
    {z : Euc n} (hz : z ∈ closedBall 0 (11 / 10 : ℝ)) {r : ℝ} (hr : r ≤ 1 / 1000)
    {ψ : OpenPartialHomeomorph (Euc n) M}
    (h : IsEllipticChart g (1 / 2) 2 (Φ z) r ψ) : ψ '' ball 0 r ⊆ Φ '' ball 0 (6 / 5 : ℝ) := by
  rintro _ ⟨y,hy,rfl⟩
  apply embedded_disk_movingBall_subset (by norm_num : (0:ℝ) < 6 / 5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (0:ℝ) ≤ 1 / 100) (by norm_num)
    ((ball_subset_ball (by norm_num)).trans hsrc) hE hz
  have hd := h.chart.edist_map_le h.ellipticity (mem_ball_self h.chart.radius_pos) hy
  rw [h.chart.center, edist_dist, dist_zero_left, ← ENNReal.ofReal_mul (by norm_num)] at hd
  apply hd.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1 / 100)).mpr
  linarith [mem_ball_zero_iff.mp hy]

variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {Φ : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) (M i) ∞} {σ : ℕ → ℕ}
  {w : ∀ i, Fin n → M (σ i) → ℝ} {v : ℕ → Fin n → Euc n → ℝ}

omit [∀ i, T2Space (M i)] in
theorem IsDiskReplacementSequence.reindex
    (H : IsDiskReplacementSequence g Φ σ w v) (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    IsDiskReplacementSequence (fun i => g (σ (τ i))) (fun i => Φ (σ (τ i))) id
      (fun i => w (τ i)) (fun i => v (τ i)) :=
  ⟨strictMono_id, fun i => H.source (τ i), fun i => H.elliptic (τ i), fun i => H.smooth (τ i),
    fun i => H.coordinate_continuous (τ i), fun i => H.bound (τ i), fun i => H.agrees (τ i),
    fun i => H.harmonic (τ i), fun j => (H.residual j).comp hτ.tendsto_atTop⟩

structure HarmonicRadius.IsTrackedDisk (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i)
    (Φ : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) (M i) ∞)
    (W : TwoBallComparisons g p) : Prop where
  image : ∀ i, ∀ y ∈ closedBall 0 (4 / 3 : ℝ), (riemannianEDistOf (g i) (Φ i y) (p i)).toReal < 2
  tracks : TendstoUniformlyOn (fun i z => W.map i (Φ i z)) id atTop (closedBall 0 (4 / 3 : ℝ))

omit [∀ i, T2Space (M i)] in
theorem HarmonicRadius.IsTrackedDisk.reindex {p : ∀ i, M i} {W : TwoBallComparisons g p}
    (T : IsTrackedDisk g p Φ W) (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    IsTrackedDisk (fun i => g (τ i)) (fun i => p (τ i)) (fun i => Φ (τ i)) (W.reindex τ hτ) := by
  refine ⟨fun i => T.image (τ i), Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  exact hτ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp T.tracks ε hε)

end DifferentialGeometry

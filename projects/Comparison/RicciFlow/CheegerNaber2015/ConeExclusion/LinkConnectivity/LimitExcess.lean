import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.SmallTriangleExcess
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedInverse
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm
import RicciFlow.Geometry.Metric.EuclideanCone.Product

/-! Small excess on a unit ball of a Ricci limit, for a long segment through its center. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian.VolumeComparison Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- When the original global Ricci norms tend to zero, a sufficiently long exact
segment through any limit point has uniformly small triangle excess on its unit ball.
The marked limit need not be based at the center of the segment. -/
theorem exists_remote_pole_excess_bound_of_ricci_norm_decay {n : ℕ} (hn : 2 ≤ n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {Y : Type*} [MetricSpace Y] (b : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p b → ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ o a c x : Y, T ≤ dist o a → T ≤ dist o c → dist a o + dist c o = dist a c →
        dist x o ≤ 1 → dist a x + dist c x - dist a c ≤ ε := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim ε hε
  obtain ⟨τ, hτ, L, hL, hcomp⟩ := exists_triangle_excess_constants_of_local_ricci.{0, 0, u} n
    (show 0 < ε / 4 by positivity)
  refine ⟨2 * L + 1, by positivity, ?_⟩
  intro o a c x ha hc hmid hx
  let η := min 1 (min τ ε) / 32
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : 32 * η ≤ 1 := by dsimp [η]; linarith [min_le_left (1 : ℝ) (min τ ε)]
  have hητ : 32 * η ≤ τ := by
    dsimp [η]; linarith [(min_le_right (1 : ℝ) (min τ ε)).trans (min_le_left τ ε)]
  have hηε : 32 * η ≤ ε := by
    dsimp [η]; linarith [(min_le_right (1 : ℝ) (min τ ε)).trans (min_le_right τ ε)]
  let R := dist o b + dist a b + dist c b + dist x b + 2
  have hR : 0 < R := by dsimp [R]; positivity
  have do₀ := dist_nonneg (x := o) (y := b)
  have da₀ := dist_nonneg (x := a) (y := b)
  have dc₀ := dist_nonneg (x := c) (y := b)
  have dx₀ := dist_nonneg (x := x) (y := b)
  have hηR : η < R := by dsimp [R]; linarith
  let d : ℝ := ((n - 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < n - 1 by omega)
  obtain ⟨i, ⟨f, hf0, hfd, hden⟩, hnorm, hi⟩ :=
    ((hlim (2 * R) (by positivity) η hη).and
      (hRic.and (hδ.eventually_lt_const (show 0 < d * τ / 4 by positivity)))).exists
  obtain ⟨F, _, hF, _⟩ := exists_pointed_approximation_inverse (p i) b R η hR hη hηR
    f hf0 hfd hden
  have inR {y : Y} (hy : y = o ∨ y = a ∨ y = c ∨ y = x) : y ∈ ball b R := by
    change dist y b < R
    dsimp only [R]
    rcases hy with h | h | h | h <;> rw [h] <;> linarith
  let O : ball b R := ⟨o, inR (Or.inl rfl)⟩
  let A : ball b R := ⟨a, inR (Or.inr (Or.inl rfl))⟩
  let C : ball b R := ⟨c, inR (by simp)⟩
  let X : ball b R := ⟨x, inR (by simp)⟩
  have err (s t : ball b R) : -4 * η ≤ dist (F s) (F t) - dist s.val t.val ∧
      dist (F s) (F t) - dist s.val t.val ≤ 4 * η := by
    have he := abs_le.mp (hF s t)
    change -(4 * η) ≤ dist (F s) (F t) - dist s.val t.val ∧
      dist (F s) (F t) - dist s.val t.val ≤ 4 * η at he
    simpa only [neg_mul] using he
  have hcmp := hcomp (Euc n) (by simp) _ (𝓡 n) (M i) (g i) (hg i) (F O) (F A) (F C)
    2 (by norm_num)
  have hlocal : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (F O) (2 * L * 2))
      (d * -τ / 2 ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := -(δ i)) (by linarith)
    exact ricciBoundedBelowOn_of_global (ricciBoundedBelow_of_metricRicci_norm_le _ _ hnorm)
  have hAO := err A O
  have hCO := err C O
  have hAC := err A C
  have hAX := err A X
  have hCX := err C X
  have hXO := err X O
  dsimp only [A, O, C, X] at hAO hCO hAC hAX hCX hXO
  rw [dist_comm o a] at ha
  rw [dist_comm o c] at hc
  have hm := hcmp hlocal (by change L * 2 ≤ dist (F O) (F A); rw [dist_comm]; linarith)
    (by change L * 2 ≤ dist (F O) (F C); rw [dist_comm]; linarith)
    (by change dist (F A) (F O) + dist (F C) (F O) - dist (F A) (F C) ≤ τ * 2; linarith)
    (F X) (by
      apply (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (g i) _ _) (by norm_num)).mpr
      change dist (F O) (F X) ≤ 2
      rw [dist_comm]
      linarith)
  change dist (F A) (F X) + dist (F C) (F X) - dist (F A) (F C) ≤ ε / 4 * 2 at hm
  linarith

end DifferentialGeometry

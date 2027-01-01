import RicciFlow.CheegerNaber2015.CodimensionTwo.EmbeddedRecovery.UniformJets
import RicciFlow.CheegerNaber2015.CodimensionTwo.EmbeddedRecovery.OneChart

/-! A marked Euclidean comparison yields one original harmonic unit chart. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))] {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {p : ∀ i, M i}
  {Φ : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) (M i) ∞}
  {w : ∀ i, Fin n → M i → ℝ} {v : ℕ → Fin n → Euc n → ℝ} {W : TwoBallComparisons g p}

omit [NeZero (Module.finrank ℝ (Euc n))] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)] in
theorem IsTrackedDisk.dist_to_base_of_inverse_small (H : IsDiskReplacementSequence g Φ id w v)
    (ht : ∀ i, p i ∈ (Φ i).target) (i : ℕ) (hnear : ‖(Φ i).symm (p i)‖ < 1 / 100)
    {z : Euc n} (hz : z ∈ closedBall 0 (11 / 10 : ℝ)) :
    (riemannianEDistOf (g i) (Φ i z) (p i)).toReal ≤ 3 / 2 := by
  let q := (Φ i).symm (p i)
  have hq : ‖q‖ < 1 / 100 := hnear
  have he : q ∈ ball 0 (131 / 100 : ℝ) := mem_ball_zero_iff.mpr (by linarith)
  have hdist := embedded_disk_edist_le ((ball_subset_ball (by norm_num)).trans (H.source i))
    (H.elliptic i) (closedBall_subset_ball (by norm_num) hz) he
  have hp : Φ i q = p i := (Φ i).right_inv' (ht i)
  change riemannianEDistOf (g i) (Φ i z) (Φ i q) ≤ _ at hdist
  rw [hp, edist_dist, ← ENNReal.ofReal_mul (by norm_num)] at hdist
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans
  rw [ENNReal.toReal_ofReal (by positivity)]
  have h := norm_sub_le z q
  rw [dist_eq_norm]
  linarith [mem_closedBall_zero_iff.mp hz]

theorem eventually_hasUnitChart_for_disk_replacements (H : IsDiskReplacementSequence g Φ id w v)
    (T : IsTrackedDisk g p Φ W) (hc : ∀ i, RiemannianMetricComplete (g i))
    (hl : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ η i)
    {b : ℝ} (hb : 0 < b) (hcharts : ∀ i x, (riemannianEDistOf (g i) x (p i)).toReal ≤ 3 / 2 →
      HasEllipticChart (g i) (1 / 2) 2 x b)
    (ht : ∀ i, p i ∈ (Φ i).target) (hn : ∀ i, ‖(Φ i).symm (p i)‖ < 1 / 100) :
    ∀ᶠ i in atTop, HasEllipticChart (g i) (1 / 2) 2 (p i) 1 := by
  obtain ⟨ε,hε,Hε⟩ := exists_jet_tolerance_for_embedded_unit_chart.{u} n
  have hC i z (hz : z ∈ closedBall 0 (11 / 10 : ℝ)) := hcharts i (Φ i z)
    (IsTrackedDisk.dist_to_base_of_inverse_small H ht i (hn i) hz)
  filter_upwards [eventually_uniform_jets_in_embedded_disk H T hc hl hη hRic hb hC hε,
    uniform_tuple_in_embedded_disk H hc hl (by norm_num : (0:ℝ) < 1 / 100)] with i hi hi'
  exact Hε (g i) (p i) (Φ i) (w i) (H.source i) (H.smooth i) (H.harmonic i) hi
    (interior_of_centered_tuple_in_unit_ball p ht hn H.source i hi')

theorem exists_unitChart_of_tracked_embeddings (hn : 2 ≤ n) (T : IsTrackedDisk g p Φ W)
    (hc : ∀ i, RiemannianMetricComplete (g i))
    (hl : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ η i)
    {b : ℝ} (hb : 0 < b) (hcharts : ∀ i x, (riemannianEDistOf (g i) x (p i)).toReal ≤ 3 / 2 →
      HasEllipticChart (g i) (1 / 2) 2 x b)
    (hs : ∀ i, ball 0 (4 / 3 : ℝ) ⊆ (Φ i).source) (ht : ∀ i, p i ∈ (Φ i).target)
    (hmark : Tendsto (fun i => (Φ i).symm (p i)) atTop (𝓝 0))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hmet : ∀ i, ∀ z ∈ (Φ i).source, ∀ a b, |pullbackMetricCoefficients (g i) (Φ i) z a b -
      ⟪a, b⟫| ≤ δ i * ‖a‖ * ‖b‖) : ∃ i, HasEllipticChart (g i) (1 / 2) 2 (p i) 1 := by
  obtain ⟨σ,w,v,H⟩ := exists_diskReplacementSequence hn hs hδ (fun i z hz =>
    hmet i z (hs i (ball_subset_ball (by norm_num) hz)))
  have hm : ∀ᶠ i in atTop, ‖(Φ (σ i)).symm (p (σ i))‖ < 1 / 100 :=
    ((hmark.comp H.strictMono.tendsto_atTop).norm.eventually_lt_const (by simp))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  let τ (i : ℕ) := i + N
  have hτ : StrictMono τ := fun _ _ h => Nat.add_lt_add_right h N
  let idx := σ ∘ τ
  have hi : StrictMono idx := H.strictMono.comp hτ
  have hf := eventually_hasUnitChart_for_disk_replacements (H.reindex τ hτ) (T.reindex idx hi)
    (fun i => hc (idx i)) (fun i => hl (idx i)) (hη.comp hi.tendsto_atTop)
    (fun i => hRic (idx i)) hb (fun i => hcharts (idx i)) (fun i => ht (idx i))
    (fun i => hN (τ i) (Nat.le_add_left _ _))
  obtain ⟨i,hgood⟩ := hf.exists
  exact ⟨idx i,hgood⟩

end DifferentialGeometry.HarmonicRadius

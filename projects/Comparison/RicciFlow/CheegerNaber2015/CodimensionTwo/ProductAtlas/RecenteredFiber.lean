import RicciFlow.CheegerNaber2015.AlmostSplitting.ProductLimitCharts
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.UnitConvergence

/-! Exact source fiber basepoints for every pointed neighbourhood of the limiting product. -/
noncomputable section
open Filter Metric Set WithLp
open scoped Topology NNReal
namespace Metric
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Every point of the product has a pointed-limit realization by actual source zeros, along
a strict subsequence with bounded center displacement. The Euclidean translation is made
on the limit product, so no source-side translations or regularity off the fiber are assumed. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.exists_recentered_exact_zeros_at_every_point
    {n k : ℕ} {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {o : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [PreconnectedSpace Y]
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] {p : Z}
    {u : ∀ i, X i → Euc k} {v : Z → Euc k}
    (h : TendstoPointedGromovHausdorffWithCoordinates X o p u v)
    (e : Z ≃ᵢ WithLp 2 (Euc k × Y)) (s₀ : Y) (he : e p = toLp 2 (0, s₀))
    (hv : ∀ z, (e z).fst = v z) (hb : ∀ i, u i (o i) = 0)
    {a A ρ : ℝ} {C : ℝ≥0} (haA : a < A) (hA : 0 < A) (hρ : 0 < ρ)
    (hu : ∀ K : ℝ, ∀ᶠ i in atTop, ContinuousOn (u i) (ball (o i) K))
    (hc : ∀ K : ℝ, ∀ᶠ i in atTop, ∀ x ∈ ball (o i) K, u i x = 0 →
      AdmitsEuclideanMetricChart n x a A ρ C) (z : Z) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x : ∀ i, X (σ i),
      (∀ i, u (σ i) (x i) = 0) ∧ (∃ B : ℝ, ∀ i, dist (x i) (o (σ i)) < B) ∧
      TendstoPointedGromovHausdorff (fun i => X (σ i)) x z := by
  let Q := WithLp 2 (Euc k × Y)
  let : ProperSpace Q := ⟨fun y r => by
    rw [← e.apply_symm_apply y, ← e.image_closedBall]
    exact (isCompact_closedBall _ _).image e.continuous⟩
  let R (i : ℕ) := (i : ℝ) + 1
  let δ (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hR (i) : 0 < R i := by dsimp [R]; positivity
  have hδ (i) : 0 < δ i := by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hRtop : Tendsto R atTop atTop := tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ))
    (fun i => by dsimp [R]; linarith) tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, F, hF, hfill, _⟩ := h.exists_subseq_fiber_approximations e s₀ he hv hb
    R δ hR hRtop hδ hδ₀ haA hA hρ hu hc
  let q : Q := toLp 2 (0, (e z).snd)
  let b : Q := toLp 2 (0, s₀)
  have hq : (e z).snd ∈ approximableTransverseValues (fun i => o (φ i)) R
      (fun i => u (φ i)) F := hfill ▸ mem_univ _
  obtain ⟨ψ, hψ, x, hx, hxb, hlim⟩ := exists_recentered_subseq_of_approximable_points
    (fun i => o (φ i)) b q (fun i w => u (φ i) w = 0) F hR hRtop hδ₀ hF hq
  let T : Q ≃ᵢ Q := (IsometryEquiv.addRight (e z).fst).withLpProdCongr 2 (IsometryEquiv.refl Y)
  have hT : T q = e z := by
    change toLp 2 ((0 : Euc k) + (e z).fst, (e z).snd) = e z
    rw [zero_add]; rfl
  refine ⟨fun i => φ (ψ i), hφ.comp hψ, x, hx, ⟨dist q b + 3, fun i => by
    linarith [hxb i]⟩, ?_⟩
  simpa only [IsometryEquiv.trans_apply, hT, e.symm_apply_apply] using
    hlim.map_target_isometryEquiv (T.trans e.symm)

end Metric

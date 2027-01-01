import RicciFlow.CheegerNaber2015.CodimensionTwo.Selection.NearCenter
import RicciFlow.CheegerNaber2015.AlmostSplitting.PointedSplitting

/-! The sequence of original near-center regular slices in (5.4). -/

noncomputable section
open Bundle Manifold Set Metric WithLp Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers
universe u v
local notation "Euc" n => EuclideanSpace ℝ (Fin n)

/-- Data chosen on one original manifold. The witness lies in the small source ball
and belongs to the same fiber to which the all-radius slicing theorem applies. -/
structure NearCenterGoodFiber {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) (τ ε : ℝ) where
  tuple : Fin (n - 2) → M → ℝ
  centered : ∀ a, tuple a p = 0
  splitting : IsComponentSplittingOnBall g tuple p 2 ε
  goodSet : Set (Euc (n - 2))
  slicing : IsSlicingGoodValueSet g p tuple ε goodSet
  value : Euc (n - 2)
  value_mem : value ∈ ball 0 τ
  good : value ∈ goodSet
  regular : ∀ x ∈ riemannianBallOf g p 2, euclideanTuple tuple x = value →
    Function.Surjective (mfderiv (𝓡 n) (𝓡 (n - 2)) (euclideanTuple tuple) x)
  witness : M
  near : witness ∈ riemannianBallOf g p τ
  fiber : euclideanTuple tuple witness = value

/-- A strict subsequence approaching the product admits good slices with both source
and target witnesses as close to the original centers as prescribed. -/
theorem exists_subseq_nearCenterGoodFiber_of_tendstoPointedGromovHausdorff_product
    {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {Y : Type v} [PseudoMetricSpace Y] (y₀ : Y)
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
      Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (toLp 2 ((0 : Euc (n - 2)), y₀)) →
    ∀ (τ ε : ℕ → ℝ), (∀ j, 0 < τ j) → (∀ j, τ j ≤ 1) → (∀ j, 0 < ε j) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Nonempty (∀ j, NearCenterGoodFiber (g (φ j)) (p (φ j)) (τ j) (ε j)) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
    Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim τ ε hτ hτ1 hε
  have hall (j : ℕ) : ∀ᶠ i in atTop, Nonempty (NearCenterGoodFiber (g i) (p i) (τ j) (ε j)) := by
    obtain ⟨δ, hδ, _, hnear⟩ := exists_regular_slicing_fiber_near_center.{u}
      n hn (hτ j) (hτ1 j) (hε j)
    let d := min δ (ε j)
    have hd : 0 < d := lt_min hδ (hε j)
    have hsplit := eventually_splitting_of_tendstoPointedGromovHausdorff_product hn M g hg p y₀
      hκ hRic hlim (by norm_num : (0 : ℝ) < 2) hd
    filter_upwards [hsplit, hκ.eventually_lt_const hd] with i hi hiκ
    obtain ⟨u, hcenter, hu⟩ := hi
    obtain ⟨G, hG, s, hs, hsG, hreg, w, hw, hws⟩ :=
      hnear (M i) (g i) (hg i) (p i) u ((hRic i).weaken_dimension_tolerance hiκ.le) hu
        (min_le_left ..)
    have hzero : euclideanTuple u (p i) = 0 := PiLp.ext hcenter
    exact ⟨⟨u, hcenter, hu.mono (min_le_right ..), G, hG, s, hzero ▸ hs, hsG, hreg, w, hw, hws⟩⟩
  choose N hN using fun j => eventually_atTop.1 (hall j)
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun j a => max (a + 1) (N (j + 1)))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    (Nat.lt_succ_self (φ j)).trans_le (le_max_left _ _)
  have hφN (j : ℕ) : N j ≤ φ j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  exact ⟨φ, hφ, ⟨fun j => (hN j (φ j) (hφN j)).some⟩⟩

end DifferentialGeometry

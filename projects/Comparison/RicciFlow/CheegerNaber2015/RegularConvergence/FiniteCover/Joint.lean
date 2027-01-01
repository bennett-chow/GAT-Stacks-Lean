import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Alignment

/-! Simultaneous alignment and cross distances for a finite set of fixed marked charts. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u
variable {n : ℕ} {J : Type*} {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] {Y : Type*} [MetricSpace Y]
  {U : TopologicalSpace.Opens Y} [ChartedSpace (Euc n) U] [IsManifold (𝓡 n) ∞ U]

private theorem exists_joint_subsequence [Finite J] (P : J → (ℕ → ℕ) → Prop)
    (refineOne : ∀ j σ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P j (σ ∘ τ))
    (keep : ∀ j σ τ, StrictMono τ → P j σ → P j (σ ∘ τ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, P j σ := by
  classical
  let := Fintype.ofFinite J
  have H (s : Finset J) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ s, P j σ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | insert j s _ ih =>
      obtain ⟨σ, hσ, hS⟩ := ih
      obtain ⟨τ, hτ, hj⟩ := refineOne j σ hσ
      refine ⟨σ ∘ τ, hσ.comp hτ, fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hj
      · exact keep l σ τ hτ (hS l hl)
  obtain ⟨σ, hσ, hP⟩ := H Finset.univ
  exact ⟨σ, hσ, fun j => hP j (Finset.mem_univ j)⟩

/-- A finite list of previously chosen moving charts admits a single subsequence with
smooth target parameterizations and quadratic-form convergence on every middle disk. -/
theorem exists_joint_alignedMovingCharts [Finite J] [NeZero (Module.finrank ℝ (Euc n))]
    [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    [ProperSpace Y] [SigmaCompactSpace U] [ConnectedSpace U] [T2Space (TangentBundle (𝓡 n) U)]
    (q : SmoothRiemannianMetric (𝓡 n) U)
    (hq : ∀ y : U, ∃ V ∈ 𝓝 y, ∀ z ∈ V, ∀ w ∈ V, riemannianEDistOf q z w = edist z w)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i) (c : J → ∀ i, M i)
    (φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ η i)
    (b : Y) (y : J → Y) (r : J → ℝ) (hr : ∀ j, 0 < r j) (hr₁ : ∀ j, r j ≤ 1)
    (hrU : ∀ j, closedBall (y j) (r j) ⊆ U)
    (h : ∀ j i, IsEllipticChart (g i) (1 / 2) 2 (c j i) (r j) (φ j i)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b,
      (∀ j, ∀ᶠ i in atTop, dist (c j i) (p i) ≤ dist (y j) b + 2) →
      (∀ j, ∀ᶠ i in atTop, dist (C.map i (c j i)) (y j) ≤ C.error i) →
      ∃ (σ : ℕ → ℕ) (e : J → OpenPartialHomeomorph (Euc n) U), StrictMono σ ∧
        ∀ j, IsAlignedMovingChart q (fun i => g (σ i)) (fun i => φ j (σ i))
          (fun i => C.map (σ i)) (r j) (e j) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C hc he
  let P (j : J) (σ : ℕ → ℕ) := ∃ e, IsAlignedMovingChart q (fun i => g (σ i))
    (fun i => φ j (σ i)) (fun i => C.map (σ i)) (r j) e
  have hOne (j : J) (σ : ℕ → ℕ) (hσ : StrictMono σ) : ∃ τ : ℕ → ℕ, StrictMono τ ∧ P j (σ ∘ τ) := by
    obtain ⟨τ, e, hτ, hA⟩ := exists_alignedMovingChart q hq (fun i => g (σ i)) (fun i => p (σ i))
      (fun i => c j (σ i)) (fun i => φ j (σ i)) (hη.comp hσ.tendsto_atTop) (fun i => hRic (σ i))
      b (y j) (hr j) (hr₁ j) (hrU j) (fun i => h j (σ i)) (C.reindex σ hσ)
      (hσ.tendsto_atTop.eventually (hc j)) (hσ.tendsto_atTop.eventually (he j))
    exact ⟨τ, hτ, e, hA⟩
  obtain ⟨σ, hσ, hA⟩ := exists_joint_subsequence P hOne (fun j σ τ hτ hP => by
    obtain ⟨e, he⟩ := hP
    exact ⟨e, he.reindex hτ⟩)
  choose e he using hA
  exact ⟨σ, e, hσ, he⟩

/-- Alignment on each fixed chart disk compares distances between points in distinct charts. -/
theorem cross_distances_of_alignedMovingCharts
    [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (q : SmoothRiemannianMetric (𝓡 n) U) (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (p : ∀ i, M i) (c : J → ∀ i, M i) (φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    (e : J → OpenPartialHomeomorph (Euc n) U) (b : Y) (y : J → Y) (r : J → ℝ)
    (hr : ∀ j, 0 < r j) (hr₁ : ∀ j, r j ≤ 1)
    (h : ∀ j i, IsEllipticChart (g i) (1 / 2) 2 (c j i) (r j) (φ j i)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b,
      (∀ j, ∀ᶠ i in atTop, dist (c j i) (p i) ≤ dist (y j) b + 2) →
      (∀ j, IsAlignedMovingChart q g (φ j) C.map (r j) (e j)) →
      ∀ j k, ∀ ε > 0, ∀ᶠ i in atTop,
        ∀ x ∈ closedBall (0 : Euc n) (r j / 128), ∀ z ∈ closedBall (0 : Euc n) (r k / 128),
          |(riemannianEDistOf (g i) (φ j i x) (φ k i z)).toReal - dist (e j x) (e k z)| < ε := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C hc A
  have obs (j : J) : ∀ᶠ i in atTop, ∀ x ∈ closedBall (0 : Euc n) (r j / 128),
      φ j i x ∈ ball (p i) (C.radius i) := by
    filter_upwards [hc j, C.radius_top.eventually_gt_atTop (dist (y j) b + 5)] with i hi hiR x hx
    have hx' := (h j i).dist_to_center_le (closedBall_subset_ball (by linarith [hr j]) hx)
    change dist (φ j i x) (c j i) ≤ 2 * ‖x‖ at hx'
    change dist (φ j i x) (p i) < _
    linarith [dist_triangle (φ j i x) (c j i) (p i), mem_closedBall_zero_iff.mp hx, hr₁ j]
  intro j k ε hε
  have hd : 0 < ε / 4 := by positivity
  filter_upwards [obs j, obs k, (A j).uniform _ hd, (A k).uniform _ hd,
    C.error_zero.eventually_lt_const hd] with i hj hk ha hb hi x hx z hz
  have hdis := dist_dist_dist_le ((e j x : U) : Y) ((e k z : U) : Y)
    (C.map i (φ j i x)) (C.map i (φ k i z))
  rw [Real.dist_eq] at hdis
  have hd₁ := abs_le.mp (C.distortion i _ (hj x hx) _ (hk z hz))
  have hd₂ := abs_le.mp hdis
  change |dist (φ j i x) (φ k i z) - dist ((e j x : U) : Y) ((e k z : U) : Y)| < ε
  rcases hd₁ with ⟨hh₁, hh₂⟩
  rcases hd₂ with ⟨hh₃, hh₄⟩
  rw [abs_lt]
  constructor <;> linarith [ha x hx, hb z hz]

end DifferentialGeometry.HarmonicRadius

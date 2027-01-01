import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Capture
import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Joint

/-! An aligned chart family covering a fixed neighborhood of the compact set on both sides. -/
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

/-- Both sides of a regular chart family cover one fixed neighborhood of the compact
set, with a factor of two of extra room inside the inner disks. The prescribed pointed
comparisons and the intrinsic metric are uniformly aligned on the middle closed disks. -/
structure IsRegularChartCover (q : SmoothRiemannianMetric (𝓡 n) U)
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} (R : RegularChartFamily J U M g)
    (p : ∀ i, M i) (F : ∀ i, M i → Y) (K : Set Y) : Prop where
  centers : ∀ j, (R.model j 0 : Y) ∈ K
  bounded : ∀ j, ∃ B : ℝ, ∀ᶠ i in atTop, ∀ x ∈ closedBall (0 : Euc n) (R.middle j),
    (riemannianEDistOf (g i) (R.chart j i x) (p i)).toReal ≤ B
  comparison : ∀ j, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ closedBall (0 : Euc n) (R.middle j),
    dist (R.model j x : Y) (F i (R.chart j i x)) < ε
  metric : ∀ j, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ closedBall (0 : Euc n) (R.middle j),
    ∀ v w : Euc n, |q.inner (R.model j x) (mfderiv (𝓡 n) (𝓡 n) (R.model j) x v)
      (mfderiv (𝓡 n) (𝓡 n) (R.model j) x w) -
      pullbackMetricCoefficients (g i) (R.chart j i) x v w| ≤ ε * ‖v‖ * ‖w‖
  neighborhoods : ∃ ρ > 0,
    (cthickening ρ K ⊆ ⋃ j, (fun x => (R.model j x : Y)) '' closedBall 0 (R.inner j / 2)) ∧
    ∀ D : ℝ, ∀ᶠ i in atTop, ∀ z, (riemannianEDistOf (g i) z (p i)).toReal < D →
      F i z ∈ cthickening ρ K → ∃ j, z ∈ R.chart j i '' ball 0 (R.inner j / 2)

theorem IsRegularChartCover.cover {q : SmoothRiemannianMetric (𝓡 n) U}
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {R : RegularChartFamily J U M g}
    {p : ∀ i, M i} {F : ∀ i, M i → Y} {K : Set Y} (H : IsRegularChartCover q R p F K)
    {z : U} (hz : (z : Y) ∈ K) : ∃ j, z ∈ R.model j '' ball 0 (R.inner j) := by
  obtain ⟨ρ, _, hcov, _⟩ := H.neighborhoods
  have hz' : (z : Y) ∈ cthickening ρ K := self_subset_cthickening K hz
  obtain ⟨j, x, hx, he⟩ := mem_iUnion.mp (hcov hz')
  exact ⟨j, x, closedBall_subset_ball (half_lt_self (R.inner_pos j)) hx, Subtype.ext he⟩

private theorem model_center_eq (q : SmoothRiemannianMetric (𝓡 n) U)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (c : ∀ i, M i)
    (φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i)) {r : ℝ} (hr : 0 < r)
    (h : ∀ i, IsEllipticChart (g i) (1 / 2) 2 (c i) r (φ i)) (F : ∀ i, M i → Y)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {y : Y}
    (hc : ∀ᶠ i in atTop, dist (F i (c i)) y ≤ δ i) {e : OpenPartialHomeomorph (Euc n) U}
    (A : IsAlignedMovingChart q g φ F r e) : (e 0 : Y) = y := by
  by_contra hne
  have hp : 0 < dist (e 0 : Y) y / 3 := by have := dist_pos.mpr hne; positivity
  obtain ⟨i, hu, he, hε⟩ := ((A.uniform _ hp).and (hc.and (hδ.eventually_lt_const hp))).exists
  have hi := hu 0 (mem_closedBall_self (by positivity))
  rw [(h i).chart.center] at hi
  linarith [dist_triangle (e 0 : Y) (F i (c i)) y]

/-- A marked finite cover gives a single common family, including uniform coverage of
source points and a fixed target neighborhood in a strictly smaller disk of each chart. -/
theorem exists_regularChartCover_of_marked_charts [Finite J] [NeZero (Module.finrank ℝ (Euc n))]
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
    (h : ∀ j i, IsEllipticChart (g i) (1 / 2) 2 (c j i) (r j) (φ j i)) {K : Set Y}
    (hK : IsCompact K) (hyK : ∀ j, y j ∈ K) (hnet : K ⊆ ⋃ j, ball (y j) (r j / 8192)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b,
      (∀ j, ∀ᶠ i in atTop, dist (c j i) (p i) ≤ dist (y j) b + 2) →
      (∀ j, ∀ᶠ i in atTop, dist (C.map i (c j i)) (y j) ≤ C.error i) →
      ∃ (σ : ℕ → ℕ) (R : RegularChartFamily J U (fun i => M (σ i)) (fun i => g (σ i))),
        StrictMono σ ∧ IsRegularChartCover q R (fun i => p (σ i)) (fun i => C.map (σ i)) K := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C hc he
  obtain ⟨σ, e, hσ, A⟩ := exists_joint_alignedMovingCharts q hq g p c φ hη hRic b y r hr hr₁ hrU h
    C hc he
  let g' i := g (σ i)
  let p' i := p (σ i)
  let c' j i := c j (σ i)
  let φ' j i := φ j (σ i)
  let C' := C.reindex σ hσ
  have hc' j := hσ.tendsto_atTop.eventually (hc j)
  have he' j := hσ.tendsto_atTop.eventually (he j)
  let R : RegularChartFamily J U (fun i => M (σ i)) g' := {
    radius := r, outer := fun j => r j / 64, middle := fun j => r j / 128
    inner := fun j => r j / 512, inner_pos := fun j => by exact div_pos (hr j) (by norm_num)
    inner_lt := fun j => by linarith [hr j]
    middle_lt := fun j => by linarith [hr j]
    outer_le := fun j => by linarith [hr j]
    center := c', chart := φ', harmonic := fun j i => h j (σ i), model := e
    source_eq := fun j => (A j).source_eq, smooth := fun j => (A j).smooth
    smooth_inverse := fun j => (A j).smooth_inverse
    cross := cross_distances_of_alignedMovingCharts q g' p' c' φ' e b y r hr hr₁
      (fun j i => h j (σ i)) C' hc' A }
  refine ⟨σ, R, hσ, ?_⟩
  have hctr (j : J) := model_center_eq q g' (c' j) (φ' j) (hr j) (fun i => h j (σ i)) C'.map
    C'.error_zero (he' j) (A j)
  refine ⟨fun j => hctr j ▸ hyK j, ?_, fun j => (A j).uniform, fun j => (A j).metric, ?_⟩
  · intro j
    refine ⟨dist (y j) b + 4, ?_⟩
    filter_upwards [hc' j] with i hi x hx
    have hx' : x ∈ closedBall (0 : Euc n) (r j / 128) := hx
    have hb := (h j (σ i)).dist_to_center_le (closedBall_subset_ball (by linarith [hr j]) hx')
    change dist (φ j (σ i) x) (c j (σ i)) ≤ 2 * ‖x‖ at hb
    change dist (φ j (σ i) x) (p (σ i)) ≤ _
    change dist (c j (σ i)) (p (σ i)) ≤ _ at hi
    linarith [mem_closedBall_zero_iff.mp hx', dist_triangle (φ j (σ i) x) (c j (σ i)) (p (σ i)),
      hr₁ j]
  obtain ⟨ρ, hρ, hsub⟩ := hK.exists_cthickening_subset_open
    (isOpen_iUnion (fun _ => isOpen_ball)) hnet
  have hhalf (j : J) : R.inner j / 2 = r j / 1024 := by change r j / 512 / 2 = _; ring
  refine ⟨ρ, hρ, fun z hz => ?_, fun D => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub hz)
    have htg := IsAlignedMovingChart.ball_subset_image q g' p' (c' j) (hr j) (φ' j)
      (fun i => h j (σ i)) b (y j) (e j) C' (hc' j) (he' j) (A j)
    exact mem_iUnion.mpr ⟨j, hhalf j ▸ htg hj⟩
  · have hcap : ∀ᶠ i in atTop, ∀ j, ∀ z ∈ ball (p' i) D,
        C'.map i z ∈ ball (y j) (r j / 4096) → z ∈ φ' j i '' ball 0 (r j / 1024) :=
      eventually_all.mpr (fun j => eventually_source_mem_chart_of_image_near g' p' (c' j) (hr j)
        (φ' j) (fun i => h j (σ i)) b (y j) C' (hc' j) (he' j) D)
    filter_upwards [hcap] with i hi z hz hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub hy)
    refine ⟨j, hhalf j ▸ hi j z hz (ball_subset_ball (by linarith [hr j]) hj)⟩

end DifferentialGeometry.HarmonicRadius

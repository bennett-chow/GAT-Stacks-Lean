import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Seeds
import RicciFlow.CheegerNaber2015.RegularConvergence.Family

/-! Smooth alignment of one moving chart with its prescribed marked comparison point. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u
variable {n : ℕ}
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] {Y : Type*} [MetricSpace Y] {U : TopologicalSpace.Opens Y}
  [ChartedSpace (Euc n) U] [IsManifold (𝓡 n) ∞ U]

/-- Smooth limit coordinates aligned with the same prescribed maps, with convergence
of the metric quadratic forms on the middle closed ball. -/
structure IsAlignedMovingChart (q : SmoothRiemannianMetric (𝓡 n) U)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i)) (F : ∀ i, M i → Y)
    (r : ℝ) (e : OpenPartialHomeomorph (Euc n) U) : Prop where
  source_eq : e.source = ball 0 (r / 64)
  smooth : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source
  smooth_inverse : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target
  uniform : ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ closedBall (0 : Euc n) (r / 128),
    dist (e x : Y) (F i (φ i x)) < ε
  metric : ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ closedBall (0 : Euc n) (r / 128), ∀ v w : Euc n,
    |q.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) -
      pullbackMetricCoefficients (g i) (φ i) x v w| ≤ ε * ‖v‖ * ‖w‖

theorem IsAlignedMovingChart.reindex {q : SmoothRiemannianMetric (𝓡 n) U}
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
    {φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i)} {F : ∀ i, M i → Y}
    {r : ℝ} {e : OpenPartialHomeomorph (Euc n) U} (h : IsAlignedMovingChart q g φ F r e)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : IsAlignedMovingChart q (fun i => g (σ i))
      (fun i => φ (σ i)) (fun i => F (σ i)) r e :=
  ⟨h.source_eq, h.smooth, h.smooth_inverse,
    fun ε hε => hσ.tendsto_atTop.eventually (h.uniform ε hε),
    fun ε hε => hσ.tendsto_atTop.eventually (h.metric ε hε)⟩

theorem IsEllipticChart.dist_to_center_le {V : Type*} [TopologicalSpace V]
    [ChartedSpace (Euc n) V] [IsManifold (𝓡 n) ∞ V]
    {g : SmoothRiemannianMetric (𝓡 n) V} {o : V} {r : ℝ} {φ : OpenPartialHomeomorph (Euc n) V}
    (h : IsEllipticChart g (1 / 2) 2 o r φ) {x : Euc n} (hx : x ∈ ball 0 r) :
    (riemannianEDistOf g (φ x) o).toReal ≤ 2 * ‖x‖ := by
  have H := h.chart.edist_map_le h.ellipticity hx (mem_ball_self h.chart.radius_pos)
  rw [h.chart.center, edist_dist, dist_zero_right, ← ENNReal.ofReal_mul (by norm_num)] at H
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) H

/-- The fixed map comparisons and bounded source centers align a genuine chart at
one regular point. Only a subsequence of the already prescribed data is taken. -/
theorem exists_alignedMovingChart [NeZero (Module.finrank ℝ (Euc n))]
    [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    [ProperSpace Y] [SigmaCompactSpace U] [ConnectedSpace U] [T2Space (TangentBundle (𝓡 n) U)]
    (q : SmoothRiemannianMetric (𝓡 n) U)
    (hq : ∀ y : U, ∃ V ∈ 𝓝 y, ∀ z ∈ V, ∀ w ∈ V, riemannianEDistOf q z w = edist z w)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p c : ∀ i, M i)
    (φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i)) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ η i)
    (b y : Y) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hrU : closedBall y r ⊆ U)
    (h : ∀ i, IsEllipticChart (g i) (1 / 2) 2 (c i) r (φ i)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b,
      (∀ᶠ i in atTop, dist (c i) (p i) ≤ dist y b + 2) →
      (∀ᶠ i in atTop, dist (C.map i (c i)) y ≤ C.error i) →
      ∃ (σ : ℕ → ℕ) (e : OpenPartialHomeomorph (Euc n) U), StrictMono σ ∧
        IsAlignedMovingChart q (fun i => g (σ i)) (fun i => φ (σ i))
          (fun i => C.map (σ i)) r e := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C hc he
  let a := r / 64
  let t := r / 128
  have ha : 0 < a := by dsimp [a]; positivity
  have har : a < r := by dsimp [a]; linarith
  have H := (hc.and he).and ((C.radius_top.eventually_gt_atTop (dist y b + 6)).and
    (C.error_zero.eventually_lt_const (show 0 < r / 4 by positivity)))
  obtain ⟨τ, hτ, hτall⟩ := extraction_forall_of_eventually (fun _ : ℕ => H)
  let f (i : ℕ) (z : closedBall (0 : Euc n) a) := C.map (τ i) (φ (τ i) z.val)
  have inB (i : ℕ) (z : closedBall (0 : Euc n) a) :
      φ (τ i) z.val ∈ ball (p (τ i)) (C.radius (τ i)) := by
    have hz := mem_closedBall_zero_iff.mp z.property
    have hz' := (h (τ i)).dist_to_center_le (closedBall_subset_ball har z.property)
    change dist (φ (τ i) z.val) (c (τ i)) ≤ 2 * ‖z.val‖ at hz'
    change dist _ _ < _
    have hcx := (hτall i).1.1
    have hrad := (hτall i).2.1
    linarith [dist_triangle (φ (τ i) z.val) (c (τ i)) (p (τ i))]
  have hdist (i : ℕ) (x z : closedBall (0 : Euc n) a) : |dist (f i x) (f i z) -
      (riemannianEDistOf (g (τ i)) (φ (τ i) x) (φ (τ i) z)).toReal| ≤ C.error (τ i) :=
    C.distortion (τ i) _ (inB i x) _ (inB i z)
  have hb (i : ℕ) (z : closedBall (0 : Euc n) a) : dist (f i z) y ≤ r := by
    let O : closedBall (0 : Euc n) a := ⟨0, mem_closedBall_self ha.le⟩
    have hd := (abs_le.mp (hdist i z O)).2
    change dist (f i z) (C.map (τ i) (φ (τ i) 0)) -
      (riemannianEDistOf (g (τ i)) (φ (τ i) z.val) (φ (τ i) 0)).toReal ≤ _ at hd
    rw [(h (τ i)).chart.center] at hd
    have hcen := (hτall i).1.2
    have hEr := (hτall i).2.2
    have hnorm := mem_closedBall_zero_iff.mp z.property
    have hz := (h (τ i)).dist_to_center_le (closedBall_subset_ball har z.property)
    dsimp only [a] at hnorm
    linarith [dist_triangle (f i z) (C.map (τ i) (c (τ i))) y]
  obtain ⟨σ, e, hσ, heS, heSm, hinv, hconv, hmet⟩ := exists_smooth_alignment_in_regular_region
    hr₁ (fun i => h (τ i)) (a := a) (s := r / 2) (t := t) (by dsimp [t]; positivity)
    (by dsimp [t, a]; linarith) (by dsimp [a]; linarith) (half_lt_self hr)
    (by dsimp [a]; linarith) (hη.comp hτ.tendsto_atTop) (fun i z => hRic (τ i) _)
    U q hq f y hb hrU (C.error_zero.comp hτ.tendsto_atTop) hdist
  refine ⟨τ ∘ σ, e, hτ.comp hσ, heS, heSm, hinv, ?_, hmet⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with i hi x hx
  exact hi ⟨x, closedBall_subset_closedBall (by dsimp [a, t]; linarith) hx⟩ hx

end DifferentialGeometry.HarmonicRadius

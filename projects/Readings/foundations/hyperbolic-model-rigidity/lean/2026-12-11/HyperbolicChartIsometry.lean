/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Comparison.Volume.PointedConvergence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ForwardDistance

/-! # From almost isometries of growing balls to an isometry on a fixed core

The maps are allowed to be arbitrary outside the balls on which they are controlled.
The target is a fixed proper space after identifying the changing target models.
The marks stay bounded and every target point is eventually covered from bounded
distance. These two conditions hold for large hyperbolic comparison charts once
the cusp count and rigidity identify their target models.
-/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace RicciFlowStacksProject.HyperbolicCharts

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Uniformly vanishing additive distortion on each fixed closed ball. -/
def VanishingBallDistortion (o : X) (F : ℕ → X → Y) : Prop :=
  ∀ r ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ p ∈ closedBall o r, ∀ q ∈ closedBall o r,
      |dist (F i p) (F i q) - dist p q| < ε

/-- Every target point eventually has a preimage in one bounded source ball. -/
def CapturesPoints (o : X) (F : ℕ → X → Y) : Prop :=
  ∀ y : Y, ∃ r : ℝ, ∀ᶠ i in atTop, ∃ p ∈ closedBall o r, F i p = y

private theorem choose_on_filter {ι α : Type*} [Nonempty α] {l : Filter ι}
    {P : ι → α → Prop} (h : ∀ᶠ i in l, ∃ x, P i x) :
    ∃ p : ι → α, ∀ᶠ i in l, P i (p i) := by
  classical
  let p (i : ι) := if h : ∃ x, P i x then h.choose else Classical.ofNonempty
  exact ⟨p, h.mono fun i hi => by simpa [p, hi] using hi.choose_spec⟩

private theorem compact_limit {ι : Type*} (u : Ultrafilter ι)
    {K : Set X} (hK : IsCompact K) {p : ι → X} (hp : ∀ᶠ i in u, p i ∈ K) :
    ∃ x ∈ K, Tendsto p u (𝓝 x) := by
  exact hK.ultrafilter_le_nhds' (u.map p) hp

private theorem common_ball (o x y : X) :
    ∃ r : ℝ, x ∈ closedBall o r ∧ y ∈ closedBall o r :=
  ⟨max (dist x o) (dist y o), mem_closedBall.mpr (le_max_left _ _),
    mem_closedBall.mpr (le_max_right _ _)⟩

private theorem mark_bounds_images [ProperSpace Y] {o : X} {b : Y} {B : ℝ}
    {F : ℕ → X → Y} (hD : VanishingBallDistortion o F)
    (hB : ∀ᶠ i in atTop, F i o ∈ closedBall b B)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) (x : X) :
    ∃ y : Y, Tendsto (fun i => F i x) u (𝓝 y) := by
  obtain ⟨r, hx, ho⟩ := common_ball o x o
  have hmem : ∀ᶠ i in u, F i x ∈ closedBall b (dist x o + 1 + B) := by
    filter_upwards [hu (hD r 1 one_pos), hu hB] with i hd hb
    have h := (abs_lt.mp (hd x hx o ho)).2
    have hm : dist (F i o) b ≤ B := hb
    exact (dist_triangle (F i x) (F i o) b).trans (by linarith)
  obtain ⟨y, _, hy⟩ := compact_limit u (isCompact_closedBall _ _) hmem
  exact ⟨y, hy⟩

private theorem pointwise_limit_isometry {o : X} {F : ℕ → X → Y} {f : X → Y}
    (hD : VanishingBallDistortion o F) {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (hf : ∀ x, Tendsto (fun i => F i x) u (𝓝 (f x))) : Isometry f := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨r, hx, hy⟩ := common_ball o x y
  have hd : Tendsto (fun i => dist (F i x) (F i y)) u (𝓝 (dist x y)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hu (hD r ε hε)] with i hi
    simpa only [Real.dist_eq] using hi x hx y hy
  exact tendsto_nhds_unique ((hf x).dist (hf y)) hd

private theorem moving_points {o : X} {F : ℕ → X → Y} {f : X → Y}
    (hD : VanishingBallDistortion o F) {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (hf : ∀ x, Tendsto (fun i => F i x) u (𝓝 (f x)))
    {r : ℝ} {p : ℕ → X} {x : X} (hpr : ∀ᶠ i in u, p i ∈ closedBall o r)
    (hp : Tendsto p u (𝓝 x)) : Tendsto (fun i => F i (p i)) u (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hthird : 0 < ε / 3 := by linarith
  let R := max r (dist x o)
  have hx : x ∈ closedBall o R := mem_closedBall.mpr (le_max_right _ _)
  filter_upwards [hu (hD R (ε / 3) hthird), hpr, Metric.tendsto_nhds.mp hp _ hthird,
    Metric.tendsto_nhds.mp (hf x) _ hthird] with i hd hr hp' hf'
  have hpR : p i ∈ closedBall o R := (show dist (p i) o ≤ r from hr).trans (le_max_left _ _)
  have h := (abs_lt.mp (hd _ hpR x hx)).2
  exact (dist_triangle (F i (p i)) (F i x) (f x)).trans_lt (by linarith)

private theorem pointwise_limit_surjective [ProperSpace X] {o : X} {F : ℕ → X → Y}
    {f : X → Y} (hD : VanishingBallDistortion o F) (hC : CapturesPoints o F)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (hf : ∀ x, Tendsto (fun i => F i x) u (𝓝 (f x))) : Function.Surjective f := by
  intro y
  let : Nonempty X := ⟨o⟩
  obtain ⟨r, hr⟩ := hC y
  obtain ⟨p, hpr⟩ := choose_on_filter (hu hr)
  have hmem := hpr.mono fun i hi => hi.1
  obtain ⟨x, _, hx⟩ := compact_limit u (isCompact_closedBall o r) hmem
  refine ⟨x, tendsto_nhds_unique (moving_points hD hu hf hmem hx) ?_⟩
  exact tendsto_const_nhds.congr' (hpr.mono fun i hi => hi.2.symm)

private theorem uniform_on_ball [ProperSpace X] {o : X} {F : ℕ → X → Y} {f : X → Y}
    (hD : VanishingBallDistortion o F) {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (hf : ∀ x, Tendsto (fun i => F i x) u (𝓝 (f x)))
    (r ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ p ∈ closedBall o r, dist (F i p) (f p) < ε := by
  classical
  let : Nonempty X := ⟨o⟩
  by_contra h
  have hbad : ∀ᶠ i in u, ∃ p ∈ closedBall o r, ε ≤ dist (F i p) (f p) := by
    have hfre : ∃ᶠ i in u, ¬ ∀ p ∈ closedBall o r, dist (F i p) (f p) < ε := by
      simpa using h
    simpa only [not_forall, not_lt, exists_prop] using hfre.eventually
  obtain ⟨p, hp⟩ := choose_on_filter hbad
  have hmem := hp.mono fun i hi => hi.1
  obtain ⟨x, _, hx⟩ := compact_limit u (isCompact_closedBall o r) hmem
  have h1 := moving_points hD hu hf hmem hx
  have h2 := (pointwise_limit_isometry hD hu hf).continuous.continuousAt.tendsto.comp hx
  have hd : Tendsto (fun i => dist (F i (p i)) (f (p i))) u (𝓝 0) := by
    simpa using h1.dist h2
  have hz := (tendsto_order.mp hd).2 ε hε
  exact ((hp.and hz).exists.elim fun _ hi => (not_lt.mpr hi.1.2) hi.2)

/-- After the targets have been identified with one proper metric space, a sequence
of increasingly accurate comparisons with bounded marks is uniformly close, on
every fixed ball, to some global surjective isometry. -/
theorem eventually_close_to_isometry [ProperSpace X] [ProperSpace Y] (o : X) (b : Y)
    (F : ℕ → X → Y) (hD : VanishingBallDistortion o F) (hC : CapturesPoints o F)
    (hB : ∃ B, ∀ᶠ i in atTop, F i o ∈ closedBall b B)
    (r ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ e : X ≃ᵢ Y, ∀ p ∈ closedBall o r, dist (F i p) (e p) < ε := by
  classical
  obtain ⟨B, hB⟩ := hB
  let good (i : ℕ) := ∃ e : X ≃ᵢ Y, ∀ p ∈ closedBall o r, dist (F i p) (e p) < ε
  change ∀ᶠ i in atTop, good i
  by_contra h
  have hbad : ∃ᶠ i : ℕ in atTop, ¬good i := by
    intro hh
    exact h (hh.mono fun _ hi => not_not.mp hi)
  let l := (atTop : Filter ℕ) ⊓ 𝓟 {i | ¬good i}
  let : NeBot l := frequently_iff_neBot.mp hbad
  let u := Ultrafilter.of l
  have hu : (u : Filter ℕ) ≤ atTop := (Ultrafilter.of_le l).trans inf_le_left
  have hnot : ∀ᶠ i in u, ¬good i :=
    ((Ultrafilter.of_le l).trans inf_le_right) (by simp)
  choose f hf using mark_bounds_images hD hB hu
  have hi := pointwise_limit_isometry hD hu hf
  have hs := pointwise_limit_surjective hD hC hu hf
  let e : X ≃ᵢ Y := ⟨Equiv.ofBijective f ⟨hi.injective, hs⟩, hi⟩
  have hgood : ∀ᶠ i in u, good i := (uniform_on_ball hD hu hf r ε hε).mono fun i h => ⟨e, h⟩
  exact (hgood.and hnot).exists.elim fun _ hi => hi.2 hi.1

namespace AlternatingLine

/-- The image of zero alternates between two points a distance two apart. -/
def mark (i : ℕ) : ℝ := if i % 2 = 0 then -1 else 1

private theorem abs_mark (i : ℕ) : |mark i| = 1 := by
  unfold mark
  split <;> norm_num

/-- A small dilation of the real line followed by the alternating translation. -/
def chart (i : ℕ) (x : ℝ) : ℝ := (1 + 1 / ((i : ℝ) + 1)) * x + mark i

theorem chart_dist (i : ℕ) (x y : ℝ) :
    dist (chart i x) (chart i y) = (1 + 1 / ((i : ℝ) + 1)) * dist x y := by
  rw [Real.dist_eq, Real.dist_eq, chart, chart]
  rw [show (1 + 1 / ((i : ℝ) + 1)) * x + mark i -
    ((1 + 1 / ((i : ℝ) + 1)) * y + mark i) =
    (1 + 1 / ((i : ℝ) + 1)) * (x-y) by ring, abs_mul, abs_of_nonneg (by positivity)]

theorem distortion : VanishingBallDistortion 0 chart := by
  intro r ε hε
  have ht : Tendsto (fun i : ℕ => (1 / ((i : ℝ) + 1)) * (2 * |r|)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * |r|)
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with i hi x hx y hy
  have hxy : dist x y ≤ 2 * |r| := by
    have h1 := mem_closedBall.mp hx
    have h2 := mem_closedBall.mp hy
    linarith [dist_triangle x 0 y, dist_comm (0 : ℝ) y, le_abs_self r]
  rw [chart_dist, show (1 + 1 / ((i : ℝ) + 1)) * dist x y - dist x y =
    (1 / ((i : ℝ) + 1)) * dist x y by ring, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hxy (by positivity)).trans_lt hi

theorem capture : CapturesPoints 0 chart := by
  intro y
  refine ⟨|y| + 1, .of_forall fun i => ?_⟩
  let a : ℝ := 1 + 1 / ((i : ℝ) + 1)
  have h1 : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha : 0 < a := zero_lt_one.trans_le h1
  refine ⟨(y - mark i) / a, ?_, ?_⟩
  · rw [mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos ha, div_le_iff₀ ha]
    calc |y - mark i| ≤ |y| + |mark i| := abs_sub _ _
         _ = |y| + 1 := by rw [abs_mark]
         _ ≤ (|y| + 1) * a := le_mul_of_one_le_right (by positivity) h1
  · change a * ((y - mark i) / a) + mark i = y
    field_simp [ha.ne']
    ring

/-- The theorem supplies an isometry on each late chart of this sequence. -/
theorem close_on_fixed_balls (r ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ e : ℝ ≃ᵢ ℝ, ∀ x ∈ closedBall 0 r, dist (chart i x) (e x) < ε := by
  apply eventually_close_to_isometry 0 0 chart distortion capture _ r ε hε
  refine ⟨1, .of_forall fun i => ?_⟩
  rw [mem_closedBall, Real.dist_eq]
  simp only [chart, mul_zero, zero_add, sub_zero, abs_mark, le_refl]

/-- No single isometry even approximates the marks of all late comparisons. -/
theorem no_fixed_isometry (e : ℝ ≃ᵢ ℝ) :
    ¬ ∀ᶠ i in atTop, dist (chart i 0) (e 0) < 1 := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have he := hN (2 * N) (by omega)
  have ho := hN (2 * N + 1) (by omega)
  have evenMark : mark (2 * N) = -1 := by simp [mark]
  have oddMark : mark (2 * N + 1) = 1 := by simp [mark]
  simp only [chart, mul_zero, zero_add, evenMark] at he
  simp only [chart, mul_zero, zero_add, oddMark] at ho
  linarith [dist_triangle (-1 : ℝ) (e 0) 1, dist_comm (e 0) 1,
    show dist (-1 : ℝ) 1 = 2 by norm_num [Real.dist_eq]]

end AlternatingLine

end RicciFlowStacksProject.HyperbolicCharts

end

/-! # Smooth pointed comparisons with changing marks on a fixed target -/

noncomputable section

open Filter Set Metric DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold Topology ENNReal

namespace RicciFlowStacksProject.HyperbolicCharts

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable (P Q : PointedRiemannianManifold.{u, v, w} I)

/-- The intrinsic distance on a connected pointed Riemannian manifold. -/
noncomputable abbrev intrinsicMetric [PreconnectedSpace P.M] : MetricSpace P.M := by
  let _ : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace I P.M
  let _ : PseudoMetricSpace P.M := P.metric.toPseudoMetricSpace
  exact MetricSpace.ofT0PseudoMetricSpace P.M

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] in
private theorem closedBall_eq [PreconnectedSpace P.M] (x : P.M) {r : ℝ} (hr : 0 ≤ r) :
    let _ := intrinsicMetric P
    closedBall x r = riemannianClosedBallOf P.metric x r := by
  let _ := intrinsicMetric P
  ext y
  change dist y x ≤ r ↔ edist x y ≤ ENNReal.ofReal r
  rw [edist_dist, dist_comm, ENNReal.ofReal_le_ofReal_iff hr]

omit [CompleteSpace E] in
private theorem intrinsic_proper [PreconnectedSpace P.M] (hc : MetricComplete P) :
    let _ := intrinsicMetric P
    ProperSpace P.M := by
  let _ := intrinsicMetric P
  constructor
  intro x r
  by_cases hr : 0 ≤ r
  · rw [closedBall_eq P x hr]
    have hcomp : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hc⟩
    exact hcomp.closedEBall_isCompact x r
  · rw [closedBall_eq_empty.mpr (lt_of_not_ge hr)]
    exact isCompact_empty

/-- One fixed Riemannian target with a potentially different mark at every index. -/
abbrev movingMarks (y : ℕ → Q.M) : PointedRiemannianSeq I := ⟨fun i => Q.repoint (y i)⟩

variable [PreconnectedSpace P.M] [PreconnectedSpace Q.M]
variable {P Q} {y : ℕ → Q.M} {φ : ℕ → ℕ}
  (F : PointedRiemannianConvergenceMaps (movingMarks Q y) P φ) (C : MetricConvergenceData F)
  (href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric)
  (hP : MetricComplete P)

private theorem edist_toReal_le_mul {x y : ℝ≥0∞} {A : ℝ} (hA : 0 ≤ A) (hy : y ≠ ⊤)
    (h : x ≤ ENNReal.ofReal A * y) : x.toReal ≤ A * y.toReal := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] using this

include C href hP in
/-- Canonical smooth pointed metric convergence controls the *ambient* distance
of every pair in a fixed source ball, including paths that might leave the chart. -/
theorem smooth_distortion :
    let _ := intrinsicMetric P
    let _ := intrinsicMetric Q
    VanishingBallDistortion P.basepoint (fun i p => (F.map i p : Q.M)) := by
  let _ := intrinsicMetric P
  let _ := intrinsicMetric Q
  change VanishingBallDistortion P.basepoint (fun i p => (F.map i p : Q.M))
  intro r ε hε
  by_cases hr : 0 ≤ r
  swap
  · exact .of_forall fun _ _ hx => (not_le.mpr (lt_of_not_ge hr) (dist_nonneg.trans hx)).elim
  let δ := min (1 / 2 : ℝ) (ε / (8 * (r + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδle : δ ≤ ε / (8 * (r + 1)) := min_le_right _ _
  have hδr : δ * (4 * r) < ε := by
    have h := (le_div_iff₀ (by linarith : 0 < 8 * (r+1))).mp hδle
    nlinarith [mul_nonneg hδ.le hr]
  let ρ := 2 * r
  obtain ⟨_, N, hN⟩ :=
    exists_pointed_inverse_distance_control C href hP ρ (by dsimp [ρ]; linarith) δ hδ
  filter_upwards [eventually_ge_atTop N, F.eventually_image_closed_ball_subset C href hP
    P.basepoint hr (by norm_num : (1 : ℝ) < 2)] with i hi hIm x hx z hz
  have hx' : x ∈ riemannianClosedBallOf P.metric P.basepoint r := by
    simpa [← closedBall_eq P _ hr] using hx
  have hz' : z ∈ riemannianClosedBallOf P.metric P.basepoint r := by
    simpa [← closedBall_eq P _ hr] using hz
  have hxb := hIm.2 ⟨x, hx', rfl⟩
  have hzb := hIm.2 ⟨z, hz', rfl⟩
  have hm : F.map i P.basepoint = ((movingMarks Q y).obj (φ i)).basepoint := F.basepoint_map i
  rw [hm] at hxb hzb
  have hpair := (hN i hi).2 _ hxb _ hzb
  have hix : (F.partialDiffeomorph i).symm (F.map i x) = x :=
    (F.partialDiffeomorph i).left_inv (hIm.1 hx')
  have hiz : (F.partialDiffeomorph i).symm (F.map i z) = z :=
    (F.partialDiffeomorph i).left_inv (hIm.1 hz')
  rw [hix, hiz] at hpair
  have hfinite (p q : Q.M) := riemannianEDistOf_ne_top Q.metric p q
  have hscale : 0 ≤ 1 + δ := by linarith
  have lower : dist x z ≤ (1 + δ) * @dist Q.M _ (F.map i x) (F.map i z) :=
    edist_toReal_le_mul hscale (hfinite _ _) hpair.1
  have upper : @dist Q.M _ (F.map i x) (F.map i z) ≤ (1 + δ) * dist x z :=
    edist_toReal_le_mul hscale (riemannianEDistOf_ne_top P.metric x z) hpair.2
  have dsrc : dist x z ≤ 2*r := by
    linarith [dist_triangle x P.basepoint z, dist_comm P.basepoint z,
      mem_closedBall.mp hx, mem_closedBall.mp hz]
  have dtarget : @dist Q.M _ (F.map i x) (F.map i z) ≤ 4*r := by
    have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hδ1 (dist_nonneg (x := x) (y := z))]
  exact abs_lt.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left dtarget hδ.le],
    by nlinarith [mul_le_mul_of_nonneg_left dsrc hδ.le, mul_nonneg hδ.le hr]⟩

include C href hP in
/-- Every point in the fixed target is eventually captured, even as the marks move. -/
theorem smooth_capture (b : Q.M) {B : ℝ}
    (hB : ∀ᶠ i in atTop, (riemannianEDistOf Q.metric b (y (φ i))).toReal ≤ B) :
    let _ := intrinsicMetric P
    CapturesPoints P.basepoint (fun i p => (F.map i p : Q.M)) := by
  let _ := intrinsicMetric P
  let _ := intrinsicMetric Q
  change CapturesPoints P.basepoint (fun i p => (F.map i p : Q.M))
  intro z
  let A := |B| + dist b z + 1
  have ha : 0 < A := by dsimp [A]; positivity
  let R := 2*A + 1
  have hr : 0 < R := by dsimp [R]; linarith
  refine ⟨R, ?_⟩
  filter_upwards [hB, F.eventually_ball_subset_image_closed_ball C href hP
    P.basepoint (A := A) (R := R) (by norm_num : (1 : ℝ) < 2) (by dsimp [R]; linarith)]
    with i hi hcap
  have hm : F.map i P.basepoint = ((movingMarks Q y).obj (φ i)).basepoint := F.basepoint_map i
  have hb : dist b (y (φ i)) ≤ B := hi
  have hz : dist (y (φ i)) z < A := by
    dsimp [A]
    linarith [dist_triangle (y (φ i)) b z, dist_comm (y (φ i)) b, le_abs_self B]
  have hball : z ∈ riemannianBallOf Q.metric (y (φ i)) A := by
    change edist (y (φ i)) z < ENNReal.ofReal A
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff ha).mpr hz
  rw [hm] at hcap
  obtain ⟨p, hp, heq⟩ := hcap.2 hball
  exact ⟨p, (closedBall_eq P P.basepoint hr.le).symm ▸ hp, heq⟩

include C href hP in
/-- Once each target has been identified with one complete Riemannian model, smooth
pointed comparison and bounded marks suffice to approximate the given chart
by a surjective isometry on every fixed source ball. -/
theorem smooth_charts_close_to_isometry (hQ : MetricComplete Q) (b : Q.M)
    (hb : ∃ B : ℝ, ∀ᶠ i in atTop, (riemannianEDistOf Q.metric b (y (φ i))).toReal ≤ B)
    (r ε : ℝ) (hε : 0 < ε) :
    let _ := intrinsicMetric P
    let _ := intrinsicMetric Q
    ∀ᶠ i in atTop, ∃ e : P.M ≃ᵢ Q.M, ∀ p ∈ closedBall P.basepoint r,
      @dist Q.M _ (F.map i p) (e p) < ε := by
  let _ := intrinsicMetric P
  let _ := intrinsicMetric Q
  let _ := intrinsic_proper P hP
  let _ := intrinsic_proper Q hQ
  obtain ⟨B, hB⟩ := hb
  apply eventually_close_to_isometry P.basepoint b (fun i p => (F.map i p : Q.M))
    (smooth_distortion F C href hP) (smooth_capture F C href hP b hB) _ r ε hε
  refine ⟨B, hB.mono fun i hi => ?_⟩
  have hm : (F.map i P.basepoint : Q.M) = y (φ i) := F.basepoint_map i
  rw [hm, mem_closedBall, dist_comm]
  exact hi


open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-- Actual identity comparison charts on every complete connected model satisfy the
smooth hypotheses and give the conclusion through the general chart theorem. -/
theorem identity_charts_on_a_model (P : PointedRiemannianManifold.{u, v, w} I)
    [PreconnectedSpace P.M] (hc : MetricComplete P) (r ε : ℝ) (hε : 0 < ε) :
    let _ := intrinsicMetric P
    ∀ᶠ _i : ℕ in atTop, ∃ e : P.M ≃ᵢ P.M, ∀ x ∈ closedBall P.basepoint r,
      dist x (e x) < ε := by
  let F := constantPointedRiemannianCGMaps P
  have h := constantPointedRiemannianCGMaps_canonicalConverges P
  let C : MetricConvergenceData F :=
    { domain := fun k => canonicalMetricSourceData F k
      converges := by
        intro K hK m δ hδ
        obtain ⟨N, hN⟩ := h.converges K hK m δ hδ
        exact ⟨N, fun k hk => ⟨subset_univ K, hN k hk⟩⟩ }
  apply smooth_charts_close_to_isometry (P := P) (Q := P) (φ := id)
    (y := fun _ => P.basepoint) F C (fun _ => rfl) hc hc P.basepoint _ r ε hε
  exact ⟨0, .of_forall fun _ => by rw [riemannianEDistOf_self]; exact le_rfl⟩

end RicciFlowStacksProject.HyperbolicCharts

end

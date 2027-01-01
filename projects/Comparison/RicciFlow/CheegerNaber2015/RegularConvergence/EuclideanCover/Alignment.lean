/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanCover.Comparisons
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicRecovery.Alignment

/-! Smooth charts aligned with prescribed comparisons of the original fixed two-balls. -/
noncomputable section
open Manifold Metric Filter Set
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
universe u
variable {n : ℕ} {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
local notation "E" => Coordinates n

structure IsAlignedTwoBallChart (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (φ : ∀ i, OpenPartialHomeomorph E (M i)) (F : ∀ i, M i → E)
    (r : ℝ) (e : OpenPartialHomeomorph E E) : Prop where
  source_eq : e.source = ball 0 (r / 64)
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  uniform : ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ closedBall (0 : E) (r / 128),
    dist (e x) (F i (φ i x)) < ε
  metric : ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ closedBall (0 : E) (r / 128), ∀ v w : E,
    |⟪fderiv ℝ e x v, fderiv ℝ e x w⟫ - pullbackMetricCoefficients (g i) (φ i) x v w|
      ≤ ε * ‖v‖ * ‖w‖

theorem IsAlignedTwoBallChart.reindex {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
    {φ : ∀ i, OpenPartialHomeomorph E (M i)} {F : ∀ i, M i → E} {r : ℝ}
    {e : OpenPartialHomeomorph E E} (h : IsAlignedTwoBallChart g φ F r e)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsAlignedTwoBallChart (fun i => g (σ i)) (fun i => φ (σ i)) (fun i => F (σ i)) r e :=
  ⟨h.source_eq, h.smooth, h.inverse, fun ε hε => hσ.tendsto_atTop.eventually (h.uniform ε hε),
    fun ε hε => hσ.tendsto_atTop.eventually (h.metric ε hε)⟩

variable [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

theorem IsEllipticChart.disk_in_twoBall {V : Type*} [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold (𝓡 n) ∞ V] [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    {G : SmoothRiemannianMetric (𝓡 n) V} {p c : V} {r : ℝ} {φ : OpenPartialHomeomorph E V}
    (h : IsEllipticChart G (1 / 2) 2 c r φ) (hr₁ : r ≤ 1)
    (hc : (riemannianEDistOf G c p).toReal ≤ 3 / 2) {x : E} (hx : x ∈ closedBall 0 (r / 32)) :
    (riemannianEDistOf G (φ x) p).toReal < 2 := by
  let := Manifold.metrizableSpace (𝓡 n) V
  let := G.toPseudoMetricSpace
  have hD := h.dist_to_center_le (closedBall_subset_ball (by linarith [h.chart.radius_pos]) hx)
  change dist (φ x) c ≤ 2 * ‖x‖ at hD
  change dist c p ≤ _ at hc
  change dist (φ x) p < 2
  linarith [dist_triangle (φ x) c p, mem_closedBall_zero_iff.mp hx]

theorem exists_alignedTwoBallChart [NeZero (Module.finrank ℝ E)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p c : ∀ i, M i)
    (φ : ∀ i, OpenPartialHomeomorph E (M i)) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (h : ∀ i, IsEllipticChart (g i) (1 / 2) 2 (c i) r (φ i))
    (hc : ∀ i, (riemannianEDistOf (g i) (c i) (p i)).toReal ≤ 3 / 2)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ η i)
    (W : TwoBallComparisons g p) :
    ∃ (σ : ℕ → ℕ) (e : OpenPartialHomeomorph E E), StrictMono σ ∧
      IsAlignedTwoBallChart (fun i => g (σ i)) (fun i => φ (σ i)) (fun i => W.map (σ i)) r e := by
  let f (i : ℕ) (x : closedBall (0 : E) (r / 32)) := W.map i (φ i x)
  have hd (i : ℕ) (x z : closedBall (0 : E) (r / 32)) : |dist (f i x) (f i z) -
      (riemannianEDistOf (g i) (φ i x) (φ i z)).toReal| ≤ W.error i :=
    W.distortion i _ ((h i).disk_in_twoBall hr₁ (hc i) x.property).le _
      ((h i).disk_in_twoBall hr₁ (hc i) z.property).le
  obtain ⟨σ, e, hσ, he, hes, hun, hm⟩ := exists_smooth_alignment_of_prescribed_comparisons
    hr₁ h (a := r / 32) (t := r / 64) (s := r / 2) (by positivity) (by linarith) (by linarith)
    (by linarith) (by linarith) hη (fun i z => hRic i _) f (fun i x => W.bounded i _)
    W.error_zero hd
  let V := ball (0 : E) (r / 64)
  let e' := e.restrOpen V isOpen_ball
  have hsrc : e'.source = V := by
    change e.source ∩ V = V
    rw [he, inter_eq_right.mpr (ball_subset_ball (by linarith : r / 64 ≤ r / 32))]
  have hsub : V ⊆ e.source := by rw [he]; exact ball_subset_ball (by linarith)
  have hs : ContDiffOn ℝ ∞ e' e'.source := by rw [hsrc]; exact hes.mono hsub
  refine ⟨σ, e', hσ, hsrc, hs, ?_, ?_, ?_⟩
  · intro y hy
    let x := e'.symm y
    have hx : x ∈ V := hsrc ▸ e'.map_target hy
    have hx' : x ∈ ball (0 : E) r := ball_subset_ball (by linarith : r / 64 ≤ r) hx
    have hinj : Function.Injective (fderiv ℝ e x) := by
      apply (injective_iff_map_eq_zero _).2
      intro v hv
      by_contra hn
      obtain ⟨i, hi⟩ := (hm (1 / 8) (by norm_num)).exists
      have hh := (abs_le.mp (hi x (ball_subset_closedBall hx) v v)).1
      rw [hv, inner_zero_left] at hh
      have hlow := (h (σ i)).ellipticity.lower x hx' v
      change (1 / 2 : ℝ)^2 * ‖v‖^2 ≤ pullbackMetricCoefficients (g (σ i)) (φ (σ i)) x v v at hlow
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hn)]
    let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ e x).toLinearMap hinj).toContinuousLinearEquiv
    have hxS := e'.map_target hy
    have hxs := hs.contDiffAt (e'.open_source.mem_nhds hxS)
    exact (e'.contDiffAt_symm (f₀' := A) hy (hxs.differentiableAt (by simp)).hasFDerivAt
      hxs).contDiffWithinAt
  · intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hun ε hε] with i hi x hx
    exact hi ⟨x, closedBall_subset_closedBall (by linarith : r / 128 ≤ r / 32) hx⟩
      (closedBall_subset_closedBall (by linarith : r / 128 ≤ r / 64) hx)
  · intro ε hε
    filter_upwards [hm ε hε] with i hi x hx
    exact hi x (closedBall_subset_closedBall (by linarith : r / 128 ≤ r / 64) hx)

end DifferentialGeometry.HarmonicRadius

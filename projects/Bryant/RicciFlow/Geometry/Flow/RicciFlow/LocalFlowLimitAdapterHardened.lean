/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterTerminal
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.BackwardEuclideanCoefficients
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.LocalPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Parameter
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-!
# The hardened local flow-limit adapter

`LocalFlowLimit` (`LocalFlowLimitAdapter`) packages DifferentialGeometry's local Hamilton
compactness for Bamler's Section 9.4. This file adds, without changing that structure or any
existing statement, what the heat-kernel lanes of Lemma 9.23 need from it (lane L1 of the scout
S-HKC, the project notes).

## The Ricci flow equation of the pull-backs

The adapter keeps the limit flow's `IsSolutionOn` but not the one of the pulled-back families.
It is recovered here for **every** `LocalFlowLimit`, from the solution property of the original
flows alone: DifferentialGeometry's `exists_local_solution_of_partialDiffeomorph` turns a solution
and a partial diffeomorphism into a solution on an open subset of the source with the pulled-back
metric, and the field `pullback_inner` identifies that metric with `pullback k`.

- `LocalFlowLimit.isSolutionOn_pullback`, `LocalFlowLimit.isSolutionOn_pullback_window`.
- `LocalFlowLimit.tendstoUniformlyOn_backward_coefficient_jets`: the backward Euclidean coefficient
  jets of the pulled-back flows converge uniformly to those of the limit flow
  (`tendstoUniformlyOn_mixed_backward_euclidean_coefficient_jets` with every hypothesis
  discharged): the input of local parabolic compactness.

## Re-centring

The chart flows of Lemma 9.23 are shifted by their base times `τ_k`; Bamler's maps live in
original time, around `lim τ_k`.

- `LocalFlowLimit.exists_limit_dist_lt`: the limit flow is uniformly continuous in time in every
  `C^m` norm on compacts, away from the initial time of the window.
- `LocalFlowLimit.tendsto_pullback_shift`, `LocalFlowLimit.tendsto_pullback_shift_of_lt`:
  convergence along time offsets tending to zero.
- `LocalFlowLimit.tendsto_recentred`: for flows shifted by base times `τ_k → τ_∞`, the pulled-back
  flows at the original times `v` converge to `v ↦ limit (v - τ_∞)` uniformly on compact
  subintervals; `LocalFlowLimit.pullback_inner_recentred` identifies them as the pull-backs of the
  original flows at the time `v`.
- `LocalFlowLimit.exists_mem_domain_chart_eq`, `LocalFlowLimit.exists_subseq_tendsto_lift`: points
  of the captured balls lift to the domain, and the lifts subconverge in its closure (moving base
  points; the limit is unchanged, only the centre moves).

## The terminal one-sided variant

At `t(x_∞) = t_max` only the backward window is available (V-9, Claim 1). The engine's terminal
time is then the base time itself, so Bamler's base-time bounds feed the engine directly.

- `backwardShiftedSolution`, `backwardBallSolution` and their solution properties.
- `exists_localFlowLimit_of_backward_bounds`: smooth Ricci flows on `[τ_i - r², τ_i]` only, with
  the bounds of Definition 9.20 on the backward window, subconverge on `[-r²/2, 0]`
  (`window_backward`) with capture radius `r/8` and ball radius `3r/4`.

## Time-preserving spacetime maps

`LocalFlowLimit.spacetimeMap k : domain × ℝ → M_{sub k} × ℝ`, `(x, v) ↦ (chart k x, v)`, into the
spacetime `M × ℝ` of the chart flow, with time the second coordinate: time-preserving
(`spacetimeMap_snd`), injective, smooth, sending the centre to the base point; the slice at the
original time `v` pulls the original metric back to the pulled-back family
(`pullback_inner_spacetimeMap`).

## Connected relatively compact balls of the limit

`LocalFlowLimit.Ball L p ρ`: an open connected subset of the domain containing `p`, inside the
`ρ`-ball of the limit metric, with compact closure in the domain. `LocalFlowLimit.exists_ball`
gives one for every small `ρ`; `Ball.tendsto`, `Ball.isSolutionOn_limit` and
`Ball.isSolutionOn_pullback` restrict the convergence and the equations to it.
-/

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

universe u

/-- The all-centre volume constant of the backward variant,
`κ = α (V(r/8)/V(r/2)) (V(r/16)/V(r/4)) / (r/16)ⁿ`, `V = V_{-r⁻²}` the model volume. -/
def backwardVolumeConstant (n : ℕ) (r α : ℝ) : ℝ :=
  α * (modelVolume (-(r ^ 2)⁻¹) n (r / 8) / modelVolume (-(r ^ 2)⁻¹) n (r / 2)) *
    (modelVolume (-(r ^ 2)⁻¹) n (r / 16) / modelVolume (-(r ^ 2)⁻¹) n (r / 4)) / (r / 16) ^ n

/-- The backward volume constant is positive. -/
theorem backwardVolumeConstant_pos {n : ℕ} (hn : n ≠ 0) {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    0 < backwardVolumeConstant n r α := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  have hV : ∀ t : ℝ, 0 < t → 0 < modelVolume (-(r ^ 2)⁻¹) n t := fun t ht =>
    modelVolume_pos hn1 ht ⟨ht.le, fun h => absurd h (not_lt.2 (neg_nonpos.2 (by positivity)))⟩
  have h1 := hV (r / 8) (by linarith)
  have h2 := hV (r / 2) (by linarith)
  have h3 := hV (r / 16) (by linarith)
  have h4 := hV (r / 4) (by linarith)
  unfold backwardVolumeConstant
  positivity

/-- The convergence window of the backward variant is `[-τ/2, 0]`. -/
theorem window_backward (τ : ℝ) : Icc ((-τ + 0) / 2) 0 = Icc (-(τ / 2)) 0 := by
  congr 1
  ring

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [SigmaCompactSpace N]

omit [SigmaCompactSpace N] in
/-- **The triangle inequality for the `C^m` distance** `metricDerivNormSupOn` on a compact set,
for a fixed reference metric. -/
theorem metricDerivNormSupOn_triangle {K : Set N} (hK : IsCompact K) (p : ℕ)
    (A B C gRef : SmoothRiemannianMetric 𝓘(ℝ, E) N) :
    metricDerivNormSupOn K p A C gRef ≤
      metricDerivNormSupOn K p A B gRef + metricDerivNormSupOn K p B C gRef :=
  metricDerivNormSupOn_le_of_forall K p A C gRef _
    (add_nonneg (Surgery.Topology.metricDerivNormSupOn_nonneg _ _ _ _ _)
      (Surgery.Topology.metricDerivNormSupOn_nonneg _ _ _ _ _))
    fun a ha x hx => (metricDerivNorm_triangle a A B C gRef x).trans
      (add_le_add (derivNorm_le_sup hK ha A B gRef hx) (derivNorm_le_sup hK ha B C gRef hx))

/-- The backward time-shifted solution `σ ↦ g(σ + c)` over `[-τ, 0]` of a metric family on
`[c - τ, c]`, as DifferentialGeometry solution data (`SolutionOn.timeShift` followed by
`SolutionOn.timeRestrict`): the window ends at the base time `c`. -/
def backwardShiftedSolution (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (c τ : ℝ) (hτ : 0 < τ) :
    SolutionOn (I := 𝓘(ℝ, E)) (M := N) (RealTimeInterval.closed (-τ) 0 (by linarith)) :=
  ((toSolutionOn g (RealTimeInterval.closed (c - τ) c (by linarith))).timeShift c).timeRestrict
    (RealTimeInterval.closed (-τ) 0 (by linarith))

omit [FiniteDimensional ℝ E] [T2Space N] [SigmaCompactSpace N] in
/-- The metric of the backward shifted solution at time `σ` is `g(σ + c)`. -/
@[simp] theorem backwardShiftedSolution_metric (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (c τ : ℝ) (hτ : 0 < τ) (σ : ℝ) :
    (backwardShiftedSolution g c τ hτ).base.metric σ = g (σ + c) :=
  rfl

omit [SigmaCompactSpace N] in
/-- The backward shifted solution of a smooth Ricci flow on `[c - τ, c]` (one-sided: nothing is
assumed after the base time `c`) is a DifferentialGeometry solution over `[-τ, 0]`. -/
theorem isSolutionOn_backwardShiftedSolution {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {c τ : ℝ} (hτ : 0 < τ) (hg : IsRicciFlowOn g (Icc (c - τ) c)) :
    IsSolutionOn (backwardShiftedSolution g c τ hτ) :=
  isSolutionOn_timeRestrict (isSolutionOn_timeShift (hg.isSolutionOn_closed (by linarith)
    subset_rfl) c) (fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    (fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)

/-- The backward shifted flow restricted to the base ball `B_{g(t₀)}(y, r)`, as
DifferentialGeometry solution data over `[-τ, 0]`. -/
def backwardBallSolution (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (t₀ : ℝ) (y : N) (r τ : ℝ)
    (hτ : 0 < τ) :
    SolutionOn (I := 𝓘(ℝ, E)) (M := baseBall g t₀ y r)
      (RealTimeInterval.closed (-τ) 0 (by linarith)) :=
  solutionOnRestrictOpen (backwardShiftedSolution g t₀ τ hτ) (baseBall g t₀ y r)

/-- The metric of the restricted backward shifted flow. -/
theorem backwardBallSolution_metric (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (t₀ : ℝ) (y : N)
    (r τ : ℝ) (hτ : 0 < τ) (σ : ℝ) :
    (backwardBallSolution g t₀ y r τ hτ).base.metric σ =
      (g (σ + t₀)).restrictOpen (baseBall g t₀ y r) :=
  rfl

/-- The restricted backward shifted flow of a smooth Ricci flow on `[t₀ - τ, t₀]` is a
DifferentialGeometry solution. -/
theorem isSolutionOn_backwardBallSolution {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {t₀ : ℝ}
    {y : N} {r τ : ℝ} (hτ : 0 < τ) (hg : IsRicciFlowOn g (Icc (t₀ - τ) t₀)) :
    IsSolutionOn (backwardBallSolution g t₀ y r τ hτ) := by
  let : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) (baseBall g t₀ y r) := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ (baseBall g t₀ y r))
  exact isSolutionOn_restrictOpen _ (isSolutionOn_backwardShiftedSolution hτ hg) _

/-- At the base time the restricted backward shifted flow is the restriction of `g(t₀)`. -/
theorem backwardBallSolution_metric_zero (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (t₀ : ℝ)
    (y : N) (r τ : ℝ) (hτ : 0 < τ) :
    (backwardBallSolution g t₀ y r τ hτ).base.metric 0 =
      (g t₀).restrictOpen (baseBall g t₀ y r) := by
  rw [backwardBallSolution_metric, zero_add]

section BackwardBounds

variable {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {t₀ : ℝ} {y : N} {r : ℝ}

/-- **Closed balls about `y` at the base time of radius `< r` are compact in the base ball**, for
the restricted backward shifted flow (whose terminal time is the base time). -/
theorem isCompact_closedBall_backwardBallSolution (hr : 0 < r)
    (hcpt : IsCompact (closure (riemannianBallOf (g t₀) y r))) {ρ : ℝ} (hρ : ρ < r) :
    IsCompact (riemannianClosedBallOf
      ((backwardBallSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric 0)
      (baseBallCenter g t₀ y hr) ρ) := by
  rw [backwardBallSolution_metric_zero]
  have h := isCompact_closedBall_ballSolution_zero (g := g) (t₀ := t₀) (y := y) hr hcpt hρ
  rwa [ballSolution_metric_zero hr] at h

/-- **`|Rm| ≤ r⁻²` everywhere on the base ball** over the backward window `[-r², 0]`. -/
theorem curvDerivNorm_backwardBallSolution_le (hr : 0 < r)
    (hRm : ∀ v ∈ Icc (t₀ - r ^ 2) t₀, ∀ z ∈ riemannianBallOf (g t₀) y r,
      curvDerivNorm 0 (g v) z ≤ (r ^ 2)⁻¹)
    {σ : ℝ} (hσ : σ ∈ Icc (-(r ^ 2)) 0) (x : baseBall g t₀ y r) :
    curvDerivNorm 0 ((backwardBallSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric σ) x ≤
      (r ^ 2)⁻¹ :=
  (curvDerivNorm_restrictOpen _ _ 0 x).trans_le
    (hRm (σ + t₀) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x x.2)

/-- **The all-centre volume bound at the base time on the base ball**, with the uniform constant
`κ = backwardVolumeConstant n r α`: every centre `x` of the closed ball of radius `r/8` about `y`
at the base time has `|B(x, r/16)| ≥ κ (r/16)ⁿ` (local Bishop–Gromov,
`allCentre_volume_of_isCompact_closure`, with the curvature bound at the base time only). -/
theorem allCentre_volume_backwardBallSolution [NeZero (Module.finrank ℝ E)] {α : ℝ} (hr : 0 < r)
    (hα : 0 ≤ α) (hcpt : IsCompact (closure (riemannianBallOf (g t₀) y r)))
    (hRm : ∀ z ∈ riemannianBallOf (g t₀) y r, curvDerivNorm 0 (g t₀) z ≤ (r ^ 2)⁻¹)
    (hvol : ENNReal.ofReal α ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) N (g t₀) (riemannianBallOf (g t₀) y (r / 2)))
    (x : baseBall g t₀ y r)
    (hx : x ∈ riemannianClosedBallOf
      ((backwardBallSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric 0)
      (baseBallCenter g t₀ y hr) (r / 8)) :
    ENNReal.ofReal (backwardVolumeConstant (Module.finrank ℝ E) r α *
        (r / 16) ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) (baseBall g t₀ y r)
        ((backwardBallSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric 0)
        (riemannianBallOf ((backwardBallSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric 0)
          x (r / 16)) := by
  rw [backwardBallSolution_metric_zero] at hx ⊢
  have hK : 0 ≤ (r ^ 2)⁻¹ := by positivity
  have hxM : riemannianEDistOf (g t₀) y (x : N) ≤ ENNReal.ofReal (r / 8) :=
    (riemannianEDistOf_le_restrictOpen (g t₀) (baseBall g t₀ y r)
      (baseBallCenter g t₀ y hr) x).trans hx
  have hA := allCentre_volume_of_isCompact_closure (g t₀) y hK hα
    (by positivity : (0 : ℝ) < r / 16) (by linarith) hcpt hRm hvol (x : N) hxM
  have hsubU : riemannianBallOf (g t₀) (x : N) (r / 16) ⊆ baseBall g t₀ y r :=
    riemannianBallOf_subset_of_edist_le (g t₀) (by positivity) (by positivity)
      (by linarith : r / 8 + r / 16 ≤ r) hxM
  let : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  have hB : riemannianVolumeMeasure 𝓘(ℝ, E) N (g t₀) (riemannianBallOf (g t₀) (x : N) (r / 16)) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) (baseBall g t₀ y r) ((g t₀).restrictOpen (baseBall g t₀ y r))
        (riemannianBallOf ((g t₀).restrictOpen (baseBall g t₀ y r)) x (r / 16)) := by
    rw [← Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset (g t₀)
      (baseBall g t₀ y r) (isOpen_riemannianBallOf _ _ _).measurableSet hsubU]
    exact MeasureTheory.measure_mono fun z hz =>
      Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset (g t₀)
        (baseBall g t₀ y r) x z hsubU hz
  have hpow : (r / 16) ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ (by positivity)
  have hκ : backwardVolumeConstant (Module.finrank ℝ E) r α * (r / 16) ^ Module.finrank ℝ E =
      α * (modelVolume (-(r ^ 2)⁻¹) (Module.finrank ℝ E) (r / 8) /
        modelVolume (-(r ^ 2)⁻¹) (Module.finrank ℝ E) (r / 2)) *
        (modelVolume (-(r ^ 2)⁻¹) (Module.finrank ℝ E) (r / 16) /
          modelVolume (-(r ^ 2)⁻¹) (Module.finrank ℝ E) (r / 4)) := by
    unfold backwardVolumeConstant
    exact div_mul_cancel₀ _ hpow
  rw [hκ]
  exact hA.trans hB

end BackwardBounds

end Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]

section Backward

variable [∀ i, SigmaCompactSpace (M i)]

/-- **The terminal one-sided local flow limit.** Let `g i` be smooth Ricci flows on the backward
windows `[τ_i - r², τ_i]` only (nothing is assumed after the base times `τ_i`, as at
`t(x_∞) = t_max`), `r, α > 0`, such that the ball `B_{g_i(τ_i)}(y_i, r)` is relatively compact,
`|Rm| ≤ r⁻²` on it over `[τ_i - r², τ_i]`, and `|B_{g_i(τ_i)}(y_i, r/2)| ≥ α`. Then the flows
restricted to the base balls and shifted in time (`backwardBallSolution`, `σ ↦ g_i(σ + τ_i)`)
subconverge locally smoothly on the backward window `[-r²/2, 0]` (`window_backward`), on a
relatively compact neighbourhood whose images contain the closed balls of radius `r/8` of
`g_i(τ_i)` about the base points and lie in the closed balls of radius `3r/16`. The radii depend
only on `r`; the volume constant only on `n`, `r` and `α` (`backwardVolumeConstant`). -/
theorem exists_localFlowLimit_of_backward_bounds [NeZero (Module.finrank ℝ E)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (τ : ℕ → ℝ) (y : ∀ i, M i)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hg : ∀ i, IsRicciFlowOn (g i) (Icc (τ i - r ^ 2) (τ i)))
    (hcpt : ∀ i, IsCompact (closure (riemannianBallOf (g i (τ i)) (y i) r)))
    (hRm : ∀ i, ∀ v ∈ Icc (τ i - r ^ 2) (τ i), ∀ z ∈ riemannianBallOf (g i (τ i)) (y i) r,
      curvDerivNorm 0 (g i v) z ≤ (r ^ 2)⁻¹)
    (hvol : ∀ i, ENNReal.ofReal α ≤ riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i (τ i))
      (riemannianBallOf (g i (τ i)) (y i) (r / 2))) :
    Nonempty (LocalFlowLimit (M := fun i => baseBall (g i) (τ i) (y i) r)
      (fun i => (backwardBallSolution (g i) (τ i) (y i) r (r ^ 2) (pow_pos hr 2)).base.metric)
      (fun i => baseBallCenter (g i) (τ i) (y i) hr) (neg_lt_zero.2 (pow_pos hr 2)) (r / 8)
      (3 * r / 4)) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hac : (r / 16) ^ 4 * ((r ^ 2)⁻¹) ^ 2 ≤ 1 := by
    have heq : (r / 16) ^ 4 * ((r ^ 2)⁻¹) ^ 2 = (r / 16 / r) ^ 4 := by
      field_simp
    rw [heq]
    exact pow_le_one₀ (by positivity) ((div_le_one hr).2 (by linarith))
  exact exists_localFlowLimit_of_solutions (E := E)
    (M := fun i => baseBall (g i) (τ i) (y i) r)
    (fun i => backwardBallSolution (g i) (τ i) (y i) r (r ^ 2) hr2)
    (fun i => isSolutionOn_backwardBallSolution hr2 (hg i))
    (fun i => baseBallCenter (g i) (τ i) (y i) hr) (neg_lt_zero.2 hr2) subset_rfl subset_rfl
    (a := r / 16) (κ := backwardVolumeConstant (Module.finrank ℝ E) r α) (K := (r ^ 2)⁻¹)
    (by positivity) (by positivity) (by linarith)
    (backwardVolumeConstant_pos (NeZero.ne _) hr hα) (by positivity) hac
    (Eventually.of_forall fun i =>
      isCompact_closedBall_backwardBallSolution hr (hcpt i) (by linarith))
    (Eventually.of_forall fun i _ hv x _ =>
      curvDerivNorm_backwardBallSolution_le hr (hRm i) hv x)
    (Eventually.of_forall fun i x hx =>
      allCentre_volume_backwardBallSolution hr hα.le (hcpt i)
        (fun z hz => hRm i (τ i) ⟨by linarith, le_rfl⟩ z hz) (hvol i) x hx)

end Backward

variable {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

namespace LocalFlowLimit

/-- The domain of a local flow limit is σ-compact: an open subset of a second-countable manifold
modelled on a finite-dimensional space. -/
instance sigmaCompactSpace_domain (L : LocalFlowLimit g y hst r R) : SigmaCompactSpace L.domain :=
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  inferInstance

section Equation

/-- **The pulled-back flows are Ricci flows.** If the original flow `g (sub k)` is a
DifferentialGeometry solution over a time interval `D`, so is its pull-back `pullback k` to the
domain of the limit, over the same `D`. This holds for every `LocalFlowLimit`, in particular for
the outputs of `exists_localFlowLimit_of_solutions` and of the chart-flow theorem. -/
theorem isSolutionOn_pullback [∀ i, SigmaCompactSpace (M i)] (L : LocalFlowLimit g y hst r R)
    (k : ℕ) {D : RealTimeInterval} (hS : IsSolutionOn (toSolutionOn (g (L.sub k)) D)) :
    IsSolutionOn (toSolutionOn (L.pullback k) D) := by
  let U := connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k))
  have : SigmaCompactSpace U :=
    (isClosed_connectedComponent (x := y (L.sub k))).sigmaCompactSpace
  have : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) U := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ U)
  obtain ⟨S', hS', hmet⟩ := Perelman.KappaSolutions.exists_local_solution_of_partialDiffeomorph
    (solutionOnRestrictOpen (toSolutionOn (g (L.sub k)) D) U)
    (isSolutionOn_restrictOpen _ hS U) (L.chart k) L.domain
    (subset_closure.trans (L.closure_subset_source k))
  have hm : S'.base.metric = L.pullback k := funext fun v =>
    SmoothRiemannianMetric.ext_inner fun x a b =>
      (hmet v x a b).trans (L.pullback_inner k v x a b).symm
  have hS'eq : toSolutionOn (L.pullback k) D = S' := by
    rw [← hm]
    rfl
  rw [hS'eq]
  exact hS'

/-- **The pulled-back flows are Ricci flows on the convergence window**
`[(s + t)/2, t]` (the interval of `isSolutionOn_limit`), when the original flow is a solution
over an interval containing it. -/
theorem isSolutionOn_pullback_window [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R) (k : ℕ)
    {D : RealTimeInterval} (hS : IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular) :
    IsSolutionOn (toSolutionOn (L.pullback k)
      (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst))) :=
  isSolutionOn_timeRestrict (L.isSolutionOn_pullback k hS) hslab hreg

/-- The convergence of a local flow limit in the form consumed by the coefficient-jet lemmas:
`C^m` convergence on compacts of the domain, uniformly on `[c, t]` for `(s + t)/2 ≤ c`, of the
pulled-back solutions to the limit solution over the convergence window. -/
theorem tendsto_window (L : LocalFlowLimit g y hst r R) {c : ℝ} (hc : (s + t) / 2 ≤ c) :
    ∀ K : Set L.domain, IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ Icc c t,
        metricDerivNormSupOn K m ((toSolutionOn (L.pullback n)
            (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst))).base.metric v)
          ((toSolutionOn L.limit
            (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst))).base.metric v)
          (L.metric.restrictOpen L.domain) < ε := fun K hK m ε hε => by
  obtain ⟨N, hN⟩ := L.tendsto K hK m ε hε
  exact ⟨N, fun n hn v hv => hN n hn v ⟨hc.trans hv.1, hv.2⟩⟩

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Schauder in
/-- **The coefficient jets of the pulled-back flows converge** (the input of local parabolic
compactness on a `LocalFlowLimit`). If the original flows are DifferentialGeometry solutions over
an interval containing the convergence window `[(s + t)/2, t]`, then for every
`c ∈ ((s + t)/2, t)`, every base point `p` of the domain, every compact backward working time set
`J ⊆ (B - t, B - c)` and every compact `K` in the Euclidean chart image, every mixed jet of the
backward Euclidean principal, drift and scalar-potential coefficients of the pulled-back flows
converges uniformly on `J × K` to the one of the limit flow. This is
`tendstoUniformlyOn_mixed_backward_euclidean_coefficient_jets` with
`S n = toSolutionOn (pullback n) window`, `S₀ = toSolutionOn limit window` and reference metric
`metric`. -/
theorem tendstoUniformlyOn_backward_coefficient_jets [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    {c : ℝ} (hac : (s + t) / 2 < c) (hct : c < t) (B : ℝ) (p : L.domain)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJc : IsCompact J) (hJt : J ⊆ Ioo (B - t) (B - c))
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKt : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) (q m : ℕ) :
    (∀ i j, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ m (fun w => iteratedDerivWithin q
        (fun σ => parabolicChartPrincipalCoefficient (fun σ' => L.pullback n (B - σ')) p i j
          (parabolicPoint σ w)) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ m (fun w => iteratedDerivWithin q
        (fun σ => parabolicChartPrincipalCoefficient (fun σ' => L.limit (B - σ')) p i j
          (parabolicPoint σ w)) J z.1) z.2) atTop (J ×ˢ K)) ∧
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ m (fun w => iteratedDerivWithin q
        (fun σ => (∑ k, parabolicChartDriftCoefficient (fun σ' => L.pullback n (B - σ')) p k
          (parabolicPoint σ w) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)) J z.1)
          z.2)
      (fun z => iteratedFDeriv ℝ m (fun w => iteratedDerivWithin q
        (fun σ => (∑ k, parabolicChartDriftCoefficient (fun σ' => L.limit (B - σ')) p k
          (parabolicPoint σ w) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)) J z.1)
          z.2) atTop (J ×ˢ K) ∧
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ m (fun w => iteratedDerivWithin q
        (fun σ => parabolicChartPotentialCoefficient (I := 𝓘(ℝ, E))
          (fun σ' x => -metricScalarAt (L.pullback n (B - σ')) x) p (parabolicPoint σ w)) J z.1)
          z.2)
      (fun z => iteratedFDeriv ℝ m (fun w => iteratedDerivWithin q
        (fun σ => parabolicChartPotentialCoefficient (I := 𝓘(ℝ, E))
          (fun σ' x => -metricScalarAt (L.limit (B - σ')) x) p (parabolicPoint σ w)) J z.1)
          z.2) atTop (J ×ˢ K) :=
  RicciFlow.Geometry.Flow.Compactness.tendstoUniformlyOn_mixed_backward_euclidean_coefficient_jets
    (fun n => toSolutionOn (L.pullback n)
      (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst)))
    (fun n => L.isSolutionOn_pullback_window n (hS n) hslab hreg)
    (toSolutionOn L.limit (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst)))
    L.isSolutionOn_limit hac hct rfl subset_rfl (L.metric.restrictOpen L.domain)
    (L.tendsto_window hac.le) B p hJ hJc hJt hK hKt q m

end Equation

section Recentring

/-- **The limit flow is continuous in time in every `C^m` norm on compacts**: on `[c, t]` with
`(s + t)/2 < c < t`, the `C^m` distance on a compact `K` between `limit σ` and `limit σ'`, measured
with the terminal metric, depends continuously on `(σ, σ')`. -/
theorem continuousOn_limit_dist (L : LocalFlowLimit g y hst r R) {c : ℝ}
    (hac : (s + t) / 2 < c) (hct : c < t) {K : Set L.domain} (hK : IsCompact K) (m : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ => metricDerivNormSupOn K m (L.limit q.1) (L.limit q.2)
      (L.metric.restrictOpen L.domain)) (Icc c t ×ˢ Icc c t) := by
  have hjoint := solution_metricCLMSection_contMDiffOn_closed
    (toSolutionOn L.limit (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst)))
    L.isSolutionOn_limit hac hct subset_rfl subset_rfl
  have hgram (x : L.domain) (i j : Fin (Module.finrank ℝ E)) :=
    chartGramOnE_joint_contDiffOn (P := ℝ) (n := ⊤) L.limit (Icc c t) hjoint x i j
  rw [← L.limit_terminal]
  refine metricDerivNormSupOn_continuousOn (fun q : ℝ × ℝ => L.limit q.1)
    (fun q : ℝ × ℝ => L.limit q.2) (fun _ : ℝ × ℝ => L.limit t) (U := univ)
    (fun x _ => ⟨(extChartAt 𝓘(ℝ, E) x).target, isOpen_extChartAt_target x,
      mem_extChartAt_target x, subset_rfl, fun i j => ⟨?_, ?_, ?_⟩⟩) hK (subset_univ _) m
  · exact (hgram x i j).comp (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn
      (fun q hq => ⟨hq.1.1, hq.2⟩)
  · exact (hgram x i j).comp (contDiff_fst.snd.prodMk contDiff_snd).contDiffOn
      (fun q hq => ⟨hq.1.2, hq.2⟩)
  · exact (hgram x i j).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
      (fun q hq => ⟨⟨hct.le, le_rfl⟩, hq.2⟩)

/-- **The limit flow is uniformly continuous in time in every `C^m` norm on compacts**, on
`[c, t]` with `(s + t)/2 < c < t`. -/
theorem exists_limit_dist_lt (L : LocalFlowLimit g y hst r R) {c : ℝ} (hac : (s + t) / 2 < c)
    (hct : c < t) {K : Set L.domain} (hK : IsCompact K) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Icc c t, ∀ σ' ∈ Icc c t, |σ - σ'| < δ →
      metricDerivNormSupOn K m (L.limit σ) (L.limit σ') (L.metric.restrictOpen L.domain) < ε := by
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (L.continuousOn_limit_dist hac hct hK m)
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hδ'⟩ := hu ε hε
  refine ⟨δ, hδ, fun σ hσ σ' hσ' hd => ?_⟩
  have hdist : dist (σ, σ') (σ, σ) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm]
    exact max_lt hδ hd
  have h : dist (metricDerivNormSupOn K m (L.limit σ) (L.limit σ')
      (L.metric.restrictOpen L.domain)) (metricDerivNormSupOn K m (L.limit σ) (L.limit σ)
      (L.metric.restrictOpen L.domain)) < ε := hδ' (σ, σ') ⟨hσ, hσ'⟩ (σ, σ) ⟨hσ, hσ⟩ hdist
  rw [metricDerivNormSupOn_self, Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans_lt h

/-- **Convergence along time offsets tending to zero.** If `e k → 0`, `(s + t)/2 < c`, `d ≤ t`
and eventually `d + e k ≤ t`, then `pullback k (σ + e k) → limit σ` in every `C^m` norm on
compacts of the domain, uniformly in `σ ∈ [c, d]`. -/
theorem tendsto_pullback_shift (L : LocalFlowLimit g y hst r R) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) {c d : ℝ} (hac : (s + t) / 2 < c) (hdt : d ≤ t)
    (hup : ∀ᶠ k in atTop, d + e k ≤ t) {K : Set L.domain} (hK : IsCompact K) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ σ ∈ Icc c d,
      metricDerivNormSupOn K m (L.pullback k (σ + e k)) (L.limit σ)
        (L.metric.restrictOpen L.domain) < ε := by
  set a := (s + t) / 2 with ha
  have hat : a < t := by rw [ha]; linarith
  set c₁ := min ((a + c) / 2) ((a + t) / 2) with hc₁
  have hac₁ : a < c₁ := lt_min (by linarith) (by linarith)
  have hc₁t : c₁ < t := (min_le_right _ _).trans_lt (by linarith)
  have hc₁c : c₁ < c := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨δ, hδ, hδ'⟩ := L.exists_limit_dist_lt hac₁ hc₁t hK m (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := L.tendsto K hK m (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ k in atTop, e k ∈ Ioo (max (-δ) (c₁ - c)) δ :=
    he.eventually (Ioo_mem_nhds (max_lt (by linarith) (by linarith)) hδ)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hsmall.and hup)
  refine ⟨max N₁ N₂, fun k hk σ hσ => ?_⟩
  obtain ⟨⟨hlo, hhi⟩, hdk⟩ := hN₂ k ((le_max_right _ _).trans hk)
  have hlo₁ : -δ < e k := (le_max_left _ _).trans_lt hlo
  have hlo₂ : c₁ - c < e k := (le_max_right _ _).trans_lt hlo
  have hv : σ + e k ∈ Icc c₁ t := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hσ₁ : σ ∈ Icc c₁ t := ⟨by linarith [hσ.1], hσ.2.trans hdt⟩
  have h1 := hN₁ k ((le_max_left _ _).trans hk) (σ + e k) ⟨by linarith [hv.1], hv.2⟩
  have h2 := hδ' (σ + e k) hv σ hσ₁ (by rw [add_sub_cancel_left, abs_lt]; exact ⟨hlo₁, hhi⟩)
  calc _ ≤ _ := metricDerivNormSupOn_triangle hK m _ (L.limit (σ + e k)) _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- `tendsto_pullback_shift` for an interval `[c, d]` strictly inside the window, `d < t`. -/
theorem tendsto_pullback_shift_of_lt (L : LocalFlowLimit g y hst r R) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) {c d : ℝ} (hac : (s + t) / 2 < c) (hdt : d < t)
    {K : Set L.domain} (hK : IsCompact K) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ σ ∈ Icc c d,
      metricDerivNormSupOn K m (L.pullback k (σ + e k)) (L.limit σ)
        (L.metric.restrictOpen L.domain) < ε :=
  L.tendsto_pullback_shift he hac hdt.le
    ((he.eventually (Iio_mem_nhds (sub_pos.2 hdt))).mono fun k hk => by
      have hk' : e k < t - d := hk
      linarith) hK m hε

/-- In original time, the pulled-back family of flows shifted by base times is the pull-back of
the original flow: for `L` a local limit of `σ ↦ g_i(σ + τ_i)`, `pullback k (v - τ_{sub k})` is the
pull-back of `g_{sub k}(v)` by `chart k`. -/
theorem pullback_inner_recentred {τ : ℕ → ℝ}
    (L : LocalFlowLimit (fun i σ => g i (σ + τ i)) y hst r R) (k : ℕ) (v : ℝ) (x : L.domain)
    (a b : TangentSpace 𝓘(ℝ, E) x) :
    (L.pullback k (v - τ (L.sub k))).inner x a b =
      ((g (L.sub k) v).restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k)))).inner
        (L.chart k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.chart k) (x : L.Q) a)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.chart k) (x : L.Q) b) := by
  have h := L.pullback_inner k (v - τ (L.sub k)) x a b
  simp only [sub_add_cancel] at h
  exact h

/-- **Re-centring at moving base times.** Let `L` be a local limit of the flows shifted by base
times, `σ ↦ g_i(σ + τ_i)`, on the window `[(s + t)/2, t]`, and let `τ_i → τ_∞`. In original time
the limit flow is `v ↦ limit (v - τ_∞)` on `[τ_∞ + (s + t)/2, τ_∞ + t]`, and the pull-backs of
the original flows at the time `v`, `pullback k (v - τ_{sub k})` (`pullback_inner_recentred`),
converge to it in every `C^m` norm on compacts of the domain, uniformly in
`v ∈ [τ_∞ + c, τ_∞ + d]` for `(s + t)/2 < c` and `d < t`. This is Bamler's
`φ_i^* g^i → g'` on `M' × I'` with time-preserving `φ_i` (`spacetimeMap`). -/
theorem tendsto_recentred {τ : ℕ → ℝ}
    (L : LocalFlowLimit (fun i σ => g i (σ + τ i)) y hst r R) {τInf : ℝ}
    (hτ : Tendsto τ atTop (𝓝 τInf)) {c d : ℝ} (hac : (s + t) / 2 < c) (hdt : d < t)
    {K : Set L.domain} (hK : IsCompact K) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc (τInf + c) (τInf + d),
      metricDerivNormSupOn K m (L.pullback k (v - τ (L.sub k))) (L.limit (v - τInf))
        (L.metric.restrictOpen L.domain) < ε := by
  have he : Tendsto (fun k => τInf - τ (L.sub k)) atTop (𝓝 0) := by
    have h : Tendsto (fun k => τInf - τ (L.sub k)) atTop (𝓝 (τInf - τInf)) :=
      tendsto_const_nhds.sub (hτ.comp L.strictMono_sub.tendsto_atTop)
    rwa [sub_self] at h
  obtain ⟨N, hN⟩ := L.tendsto_pullback_shift_of_lt he hac hdt hK m hε
  refine ⟨N, fun k hk v hv => ?_⟩
  have h := hN k hk (v - τInf) ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rwa [show v - τInf + (τInf - τ (L.sub k)) = v - τ (L.sub k) by ring] at h

/-- **Moving base points lift to the domain.** Every point of the closed `r`-ball of the
terminal metric about the base point is the image under `chart k` of a point of the domain. -/
theorem exists_mem_domain_chart_eq (L : LocalFlowLimit g y hst r R) (k : ℕ) {z : M (L.sub k)}
    (hz : z ∈ riemannianClosedBallOf (g (L.sub k) t) (y (L.sub k)) r) :
    ∃ q ∈ L.domain,
      ((L.chart k q : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k))) : M (L.sub k)) = z := by
  obtain ⟨w, ⟨q, hq, rfl⟩, rfl⟩ := L.closedBall_subset k hz
  exact ⟨q, hq, rfl⟩

/-- **Lifted base points subconverge.** Points `z k` of the closed `r`-balls of the terminal
metrics about the base points lift to points `q k` of the domain (`chart k (q k) = z k`), and a
subsequence of the lifts converges to a point of the closure of the domain (which lies in the
source of every chart). The limit flow and the charts are unchanged. -/
theorem exists_subseq_tendsto_lift (L : LocalFlowLimit g y hst r R) (z : ∀ k, M (L.sub k))
    (hz : ∀ k, z k ∈ riemannianClosedBallOf (g (L.sub k) t) (y (L.sub k)) r) :
    ∃ q : ℕ → L.Q, (∀ k, q k ∈ L.domain ∧
      ((L.chart k (q k) : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k))) :
        M (L.sub k)) = z k) ∧
      ∃ qInf ∈ closure (L.domain : Set L.Q), ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (q ∘ φ) atTop (𝓝 qInf) := by
  choose q hq hqz using fun k => L.exists_mem_domain_chart_eq k (hz k)
  obtain ⟨qInf, hqInf, φ, hφ, hlim⟩ :=
    L.isCompact_closure_domain.tendsto_subseq fun k => subset_closure (hq k)
  exact ⟨q, fun k => ⟨hq k, hqz k⟩, qInf, hqInf, φ, hφ, hlim⟩

end Recentring

section Spacetime

/-- **The time-preserving spacetime map** of the `k`-th chart: `(x, v) ↦ (chart k x, v)` from the
spacetime `domain × ℝ` of the limit into the spacetime `M (sub k) × ℝ` of the chart flow (time
the second coordinate). For flows shifted by base times, the time `v` is original time: the slice
at `v` pulls `g_{sub k}(v)` back to `pullback k (v - τ_{sub k})` (`pullback_inner_spacetimeMap`),
which converges to `limit (v - τ_∞)` (`tendsto_recentred`). -/
def spacetimeMap (L : LocalFlowLimit g y hst r R) (k : ℕ) : L.domain × ℝ → M (L.sub k) × ℝ :=
  fun p => (((L.chart k p.1 : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k))) :
    M (L.sub k)), p.2)

/-- The spatial part of the spacetime map is the chart. -/
@[simp] theorem spacetimeMap_fst (L : LocalFlowLimit g y hst r R) (k : ℕ) (p : L.domain × ℝ) :
    (L.spacetimeMap k p).1 =
      ((L.chart k p.1 : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k))) : M (L.sub k)) :=
  rfl

/-- **The spacetime map is time-preserving.** -/
@[simp] theorem spacetimeMap_snd (L : LocalFlowLimit g y hst r R) (k : ℕ) (p : L.domain × ℝ) :
    (L.spacetimeMap k p).2 = p.2 :=
  rfl

/-- The spacetime map sends the limit base point at time `v` to the base point at time `v`. -/
theorem spacetimeMap_center (L : LocalFlowLimit g y hst r R) (k : ℕ) (v : ℝ) :
    L.spacetimeMap k (⟨L.center, L.center_mem⟩, v) = (y (L.sub k), v) :=
  Prod.ext (L.chart_center k) rfl

/-- **The spacetime map is injective.** -/
theorem injective_spacetimeMap (L : LocalFlowLimit g y hst r R) (k : ℕ) :
    Function.Injective (L.spacetimeMap k) := by
  rintro ⟨x, v⟩ ⟨x', v'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext (Subtype.ext ?_) h2
  exact (L.chart k).injOn (L.closure_subset_source k (subset_closure x.2))
    (L.closure_subset_source k (subset_closure x'.2)) (Subtype.ext h1)

/-- **The spacetime map is smooth.** -/
theorem contMDiff_spacetimeMap (L : LocalFlowLimit g y hst r R) (k : ℕ) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ (L.spacetimeMap k) := by
  have hchart : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun x : L.domain => (L.chart k (x : L.Q))) :=
    (L.chart k).contMDiffOn.comp_contMDiff contMDiff_subtype_val
      fun x => L.closure_subset_source k (subset_closure x.2)
  exact ((contMDiff_subtype_val.comp hchart).comp contMDiff_fst).prodMk contMDiff_snd

/-- **The metric pull-back identity of the spacetime map.** For a local limit of flows shifted by
base times, `σ ↦ g_i(σ + τ_i)`, the slice of `spacetimeMap k` at the original time `v` pulls the
original metric `g_{sub k}(v)` at the image point back to `pullback k (v - τ_{sub k})`. -/
theorem pullback_inner_spacetimeMap {τ : ℕ → ℝ}
    (L : LocalFlowLimit (fun i σ => g i (σ + τ i)) y hst r R) (k : ℕ) (x : L.domain) (v : ℝ)
    (a b : TangentSpace 𝓘(ℝ, E) x) :
    (L.pullback k (v - τ (L.sub k))).inner x a b =
      (g (L.sub k) (L.spacetimeMap k (x, v)).2).inner (L.spacetimeMap k (x, v)).1
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.chart k) (x : L.Q) a)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.chart k) (x : L.Q) b) :=
  L.pullback_inner_recentred k v x a b

end Spacetime

section Balls

/-- **A connected, relatively compact ball of the limit** about a point `p` of the domain: an
open connected subset of the domain containing `p`, contained in the ball of radius `ρ` of the
terminal limit metric, with compact closure in the domain. -/
structure Ball (L : LocalFlowLimit g y hst r R) (p : L.domain) (ρ : ℝ) where
  /-- The open subset of the domain. -/
  opens : Opens L.domain
  /-- It is connected. -/
  isConnected : IsConnected (opens : Set L.domain)
  /-- It contains the centre `p`. -/
  mem : p ∈ opens
  /-- It lies in the ball of radius `ρ` of the terminal limit metric. -/
  subset_ball : (opens : Set L.domain) ⊆ riemannianBallOf (L.metric.restrictOpen L.domain) p ρ
  /-- Its closure in the domain is compact. -/
  isCompact_closure : IsCompact (closure (opens : Set L.domain))

/-- **Connected relatively compact balls exist** about every point `p` of the domain, for every
radius `ρ ∈ (0, ρ₀]`: the connected component of `p` in the metric ball of radius `ρ`. -/
theorem exists_ball (L : LocalFlowLimit g y hst r R) (p : L.domain) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → Nonempty (L.Ball p ρ) := by
  obtain ⟨ρ₀, hρ₀, hcpt, -⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (L.metric.restrictOpen L.domain) p univ_mem
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρρ₀ => ?_⟩
  have : LocallyConnectedSpace L.domain := ChartedSpace.locallyConnectedSpace E L.domain
  have hBo : IsOpen (riemannianBallOf (L.metric.restrictOpen L.domain) p ρ) :=
    isOpen_riemannianBallOf _ _ _
  have hpB : p ∈ riemannianBallOf (L.metric.restrictOpen L.domain) p ρ := by
    change riemannianEDistOf _ p p < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρ
  refine ⟨⟨⟨connectedComponentIn (riemannianBallOf (L.metric.restrictOpen L.domain) p ρ) p,
    hBo.connectedComponentIn⟩, isConnected_connectedComponentIn_iff.2 hpB,
    mem_connectedComponentIn hpB, connectedComponentIn_subset _ _, ?_⟩⟩
  refine hcpt.of_isClosed_subset isClosed_closure
    (closure_minimal (fun z hz => ?_) (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _))
  have hzB : z ∈ riemannianBallOf (L.metric.restrictOpen L.domain) p ρ :=
    connectedComponentIn_subset _ _ hz
  have hzB' : riemannianEDistOf (L.metric.restrictOpen L.domain) p z < ENNReal.ofReal ρ := hzB
  exact hzB'.le.trans (ENNReal.ofReal_le_ofReal hρρ₀)

namespace Ball

variable {L : LocalFlowLimit g y hst r R} {p : L.domain} {ρ : ℝ}

/-- A ball is σ-compact (an open subset of the domain). -/
instance sigmaCompactSpace (B : L.Ball p ρ) : SigmaCompactSpace B.opens :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) B.opens.isOpen)

/-- A ball is a connected space. -/
theorem connectedSpace (B : L.Ball p ρ) : ConnectedSpace B.opens :=
  isConnected_iff_connectedSpace.mp B.isConnected

/-- The closure of a ball in the limit manifold is compact. -/
theorem isCompact_closure_image (B : L.Ball p ρ) :
    IsCompact (closure (Subtype.val '' (B.opens : Set L.domain) : Set L.Q)) := by
  have hc := B.isCompact_closure.image continuous_subtype_val
  exact hc.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono subset_closure) hc.isClosed)

/-- The closure of a ball in the limit manifold lies in the domain. -/
theorem closure_image_subset_domain (B : L.Ball p ρ) :
    closure (Subtype.val '' (B.opens : Set L.domain) : Set L.Q) ⊆ (L.domain : Set L.Q) := by
  have hc := B.isCompact_closure.image continuous_subtype_val
  refine (closure_minimal (image_mono subset_closure) hc.isClosed).trans ?_
  rintro _ ⟨z, -, rfl⟩
  exact z.2

/-- **The convergence restricted to a ball**: for every compact `K` of the ball and every order
`m`, the restricted pulled-back families converge to the restricted limit flow in `C^m` on `K`,
uniformly on the window `[(s + t)/2, t]`. -/
theorem tendsto (B : L.Ball p ρ) (K : Set B.opens) (hK : IsCompact K) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc ((s + t) / 2) t,
      metricDerivNormSupOn K m ((L.pullback k v).restrictOpen B.opens)
        ((L.limit v).restrictOpen B.opens)
        ((L.metric.restrictOpen L.domain).restrictOpen B.opens) < ε := by
  obtain ⟨N, hN⟩ := L.tendsto (Subtype.val '' K) (hK.image continuous_subtype_val) m ε hε
  exact ⟨N, fun k hk v hv =>
    (metricDerivNormSupOn_restrictOpen _ _ _ B.opens K m).trans_lt (hN k hk v hv)⟩

/-- At the terminal time the restricted limit flow is the restricted limit metric. -/
theorem limit_terminal (B : L.Ball p ρ) :
    (L.limit t).restrictOpen B.opens = (L.metric.restrictOpen L.domain).restrictOpen B.opens := by
  rw [L.limit_terminal]

/-- The restricted limit flow is a Ricci flow on the convergence window. -/
theorem isSolutionOn_limit (B : L.Ball p ρ) :
    IsSolutionOn (toSolutionOn (fun v => (L.limit v).restrictOpen B.opens)
      (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst))) := by
  have : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) B.opens := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ B.opens)
  exact isSolutionOn_restrictOpen _ L.isSolutionOn_limit B.opens

/-- The restricted pulled-back flows are Ricci flows over `D` when the original flows are. -/
theorem isSolutionOn_pullback [∀ i, SigmaCompactSpace (M i)] (B : L.Ball p ρ) (k : ℕ)
    {D : RealTimeInterval}
    (hS : IsSolutionOn (toSolutionOn (g (L.sub k)) D)) :
    IsSolutionOn (toSolutionOn (fun v => (L.pullback k v).restrictOpen B.opens) D) := by
  have : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) B.opens := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ B.opens)
  exact isSolutionOn_restrictOpen _ (L.isSolutionOn_pullback k hS) B.opens

end Ball

end Balls

end LocalFlowLimit

end RicciFlow.Geometry.LocalFlowLimitAdapter

end

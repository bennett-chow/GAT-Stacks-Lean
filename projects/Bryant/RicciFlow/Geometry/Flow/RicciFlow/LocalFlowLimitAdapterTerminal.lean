/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterBishopGromov
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import DifferentialGeometry.Geometry.Measure.BallComparison
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-!
# Terminal-time data on the base ball: from Bamler's bounds to the engine's hypotheses

Definition 9.20 bounds a Ricci flow at the **base time** `t₀ = t(x_i)`: the ball
`B_{g(t₀)}(y, r)` is relatively compact, `|Rm| ≤ r⁻²` on it over the two-sided window
`[t₀ - r², t₀ + r²]`, and a ball about `y` has volume at least `α`. The local flow-limit engine
asks for its hypotheses at the **terminal time** of its window. This file supplies them, with
constants depending only on `n`, `r` and `α`, for the flow **restricted to the base ball**
`U = B_{g(t₀)}(y, r)` (`baseBall`) and shifted in time (`ballSolution`, the times `σ ∈ [-r², r²]`
are `t₀ + σ`), at the terminal time `σ = r²/3`.

On `U` the curvature bound holds everywhere, so the metrics at the times `0` and `r²/3` are
uniformly equivalent there with factor `L = exp(2n²/3)` (`distortion`, from DifferentialGeometry
`metric_inner_exp_bounds_of_curvature_bound`), distances and ball volumes are compared through the
global comparison lemmas on `U` (`edistOf_le_of_quad`,
`riemannianVolumeMeasure_ball_le_of_inner_bounds`), and the volume of balls about `y` at the base
time is bounded below by the local Bishop–Gromov inequality
(`allCentre_volume_of_isCompact_closure`).

## Main results

- `isSolutionOn_ballSolution`: the restricted shifted flow is a DifferentialGeometry solution.
- `curvDerivNorm_ballSolution_le`: `|Rm| ≤ r⁻²` everywhere on `U` over `[-r², r²]`.
- `isCompact_closedBall_ballSolution`: the closed ball of radius `3r₂/2` about `y` at the terminal
  time is compact in `U`, `r₂ = terminalRadius n r = r/(2√L)`.
- `allCentre_volume_ballSolution`: every centre of the closed ball of radius `r₂/8` about `y` at
  the terminal time has `|B(x, r₂/4)| ≥ κ (r₂/4)ⁿ`, `κ = terminalVolumeConstant n r α > 0`.
-/

open Set Filter TopologicalSpace Bundle
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

universe u

/-- The metric distortion factor `L = exp(2n²/3)` over one third of the window under
`|Rm| ≤ r⁻²`. -/
def distortion (n : ℕ) : ℝ :=
  Real.exp (2 * (n : ℝ) ^ 2 / 3)

/-- The terminal radius `r₂ = r/(2√L)`. -/
def terminalRadius (n : ℕ) (r : ℝ) : ℝ :=
  r / (2 * Real.sqrt (distortion n))

/-- The terminal all-centre volume constant `κ(n, r, α)`. -/
def terminalVolumeConstant (n : ℕ) (r α : ℝ) : ℝ :=
  α * (modelVolume (-(r ^ 2)⁻¹) n (r / 8) / modelVolume (-(r ^ 2)⁻¹) n (r / 2)) *
      (modelVolume (-(r ^ 2)⁻¹) n (terminalRadius n r / (2 * Real.sqrt (distortion n))) /
        modelVolume (-(r ^ 2)⁻¹) n (r / 4)) / Real.sqrt (distortion n ^ n) *
    (modelVolume (-(r ^ 2)⁻¹) n (terminalRadius n r / 8) /
      modelVolume (-(r ^ 2)⁻¹) n (terminalRadius n r / 2)) *
    (modelVolume (-(r ^ 2)⁻¹) n (terminalRadius n r / 4) /
      modelVolume (-(r ^ 2)⁻¹) n (terminalRadius n r / 4)) / (terminalRadius n r / 4) ^ n

/-- `L ≥ 1`. -/
theorem one_le_distortion (n : ℕ) : 1 ≤ distortion n :=
  Real.one_le_exp (by positivity)

/-- `√L ≥ 1`. -/
theorem one_le_sqrt_distortion (n : ℕ) : 1 ≤ Real.sqrt (distortion n) :=
  Real.one_le_sqrt.2 (one_le_distortion n)

/-- The terminal radius is positive. -/
theorem terminalRadius_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < terminalRadius n r :=
  div_pos hr (by linarith [one_le_sqrt_distortion n])

/-- `√L · r₂ = r/2`. -/
theorem sqrt_distortion_mul_terminalRadius (n : ℕ) (r : ℝ) :
    Real.sqrt (distortion n) * terminalRadius n r = r / 2 := by
  have h := one_le_sqrt_distortion n
  unfold terminalRadius
  field_simp

/-- The terminal volume constant is positive. -/
theorem terminalVolumeConstant_pos {n : ℕ} (hn : n ≠ 0) {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    0 < terminalVolumeConstant n r α := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  have hK : 0 < (r ^ 2)⁻¹ := by positivity
  have hV : ∀ t : ℝ, 0 < t → 0 < modelVolume (-(r ^ 2)⁻¹) n t := fun t ht =>
    modelVolume_pos hn1 ht ⟨ht.le, fun h => absurd h (by linarith)⟩
  have hr₂ := terminalRadius_pos n hr
  have hsL := one_le_sqrt_distortion n
  have hL : 0 < Real.sqrt (distortion n ^ n) :=
    Real.sqrt_pos.2 (pow_pos (by linarith [one_le_distortion n]) n)
  unfold terminalVolumeConstant
  have h1 := hV (r / 8) (by linarith)
  have h2 := hV (r / 2) (by linarith)
  have h3 := hV (terminalRadius n r / (2 * Real.sqrt (distortion n))) (by positivity)
  have h4 := hV (r / 4) (by linarith)
  have h5 := hV (terminalRadius n r / 8) (by linarith)
  have h6 := hV (terminalRadius n r / 2) (by linarith)
  have h7 := hV (terminalRadius n r / 4) (by linarith)
  positivity

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [SigmaCompactSpace N]

/-- The base ball `B_{g(t₀)}(y, r)` as an open subset. -/
def baseBall (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (t₀ : ℝ) (y : N) (r : ℝ) : Opens N :=
  ⟨riemannianBallOf (g t₀) y r, isOpen_riemannianBallOf _ _ _⟩

/-- The base ball is σ-compact (an open subset of a σ-compact manifold). -/
instance sigmaCompactSpace_baseBall (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (t₀ : ℝ) (y : N)
    (r : ℝ) : SigmaCompactSpace (baseBall g t₀ y r) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) (baseBall g t₀ y r).isOpen)

/-- The base point as a point of the base ball. -/
def baseBallCenter (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (t₀ : ℝ) (y : N) {r : ℝ}
    (hr : 0 < r) : baseBall g t₀ y r :=
  ⟨y, by
    change riemannianEDistOf (g t₀) y y < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hr⟩

/-- The flow restricted to the base ball and shifted in time, `σ ↦ g(σ + t₀)` on `U`, as
DifferentialGeometry solution data over `[-τ, τ]`. -/
def ballSolution (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (t₀ : ℝ) (y : N) (r τ : ℝ)
    (hτ : 0 < τ) :
    SolutionOn (I := 𝓘(ℝ, E)) (M := baseBall g t₀ y r)
      (RealTimeInterval.closed (-τ) τ (by linarith)) :=
  solutionOnRestrictOpen (shiftedSolution g t₀ τ hτ) (baseBall g t₀ y r)

/-- The metric of the restricted shifted flow. -/
theorem ballSolution_metric (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (t₀ : ℝ) (y : N)
    (r τ : ℝ) (hτ : 0 < τ) (σ : ℝ) :
    (ballSolution g t₀ y r τ hτ).base.metric σ = (g (σ + t₀)).restrictOpen (baseBall g t₀ y r) :=
  rfl

/-- The restricted shifted flow of a smooth Ricci flow on `[t₀ - τ, t₀ + τ]` is a
DifferentialGeometry solution. -/
theorem isSolutionOn_ballSolution {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {t₀ : ℝ} {y : N}
    {r τ : ℝ} (hτ : 0 < τ) (hg : IsRicciFlowOn g (Icc (t₀ - τ) (t₀ + τ))) :
    IsSolutionOn (ballSolution g t₀ y r τ hτ) := by
  let : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) (baseBall g t₀ y r) := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ (baseBall g t₀ y r))
  exact isSolutionOn_restrictOpen _ (isSolutionOn_shiftedSolution hτ hg) _

section Bounds

variable {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {t₀ : ℝ} {y : N} {r : ℝ}

/-- At time `0` the restricted shifted flow is the restriction of `g(t₀)`. -/
theorem ballSolution_metric_zero (hr : 0 < r) :
    (ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric 0 =
      (g t₀).restrictOpen (baseBall g t₀ y r) := by
  rw [ballSolution_metric, zero_add]

/-- **`|Rm| ≤ r⁻²` everywhere on the base ball** over the window `[-r², r²]`. -/
theorem curvDerivNorm_ballSolution_le (hr : 0 < r)
    (hRm : ∀ s ∈ Icc (t₀ - r ^ 2) (t₀ + r ^ 2), ∀ z ∈ riemannianBallOf (g t₀) y r,
      curvDerivNorm 0 (g s) z ≤ (r ^ 2)⁻¹)
    {σ : ℝ} (hσ : σ ∈ Icc (-(r ^ 2)) (r ^ 2)) (x : baseBall g t₀ y r) :
    curvDerivNorm 0 ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric σ) x ≤
      (r ^ 2)⁻¹ :=
  (curvDerivNorm_restrictOpen _ _ 0 x).trans_le
    (hRm (σ + t₀) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x x.2)

/-- **Uniform equivalence of the metrics at the times `0` and `r²/3` on the base ball**, with
factor `L = distortion n`. -/
theorem inner_ballSolution_le (hr : 0 < r) (hg : IsRicciFlowOn g (Icc (t₀ - r ^ 2) (t₀ + r ^ 2)))
    (hRm : ∀ s ∈ Icc (t₀ - r ^ 2) (t₀ + r ^ 2), ∀ z ∈ riemannianBallOf (g t₀) y r,
      curvDerivNorm 0 (g s) z ≤ (r ^ 2)⁻¹)
    (x : baseBall g t₀ y r) (v : TangentSpace 𝓘(ℝ, E) x) :
    ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric (r ^ 2 / 3)).inner x v v ≤
        distortion (Module.finrank ℝ E) *
          ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric 0).inner x v v ∧
      ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric 0).inner x v v ≤
        distortion (Module.finrank ℝ E) *
          ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric (r ^ 2 / 3)).inner x v v := by
  set S := ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2) with hSdef
  have hS : IsSolutionOn S := isSolutionOn_ballSolution (pow_pos hr 2) hg
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hsq : ∀ u ∈ Icc (-(r ^ 2)) (r ^ 2),
      Tensor0SBundle.normSq0S (S.base.metric u) x 4 (S.base.rm04 u x) ≤ ((r ^ 2)⁻¹) ^ 2 := by
    intro u hu
    have h := curvDerivNorm_ballSolution_le hr hRm hu x
    rw [curvDerivNorm_zero_eq_sqrt] at h
    change Tensor0SBundle.normSq0S (S.base.metric u) x 4 (metricRm04 (S.base.metric u) x) ≤ _
    rw [metricRm04_apply]
    by_cases h0 :
        0 ≤ Tensor0SBundle.normSq0S (S.base.metric u) x 4 (metricRm04At (S.base.metric u) x)
    · rw [← Real.sq_sqrt h0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    · exact (lt_of_not_ge h0).le.trans (sq_nonneg _)
  have hexp : ∀ s t : ℝ, |s - t| = r ^ 2 / 3 →
      Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (((r ^ 2)⁻¹) ^ 2) * |s - t|) =
        distortion (Module.finrank ℝ E) := by
    intro s t hst
    rw [hst, Real.sqrt_sq (by positivity), distortion]
    congr 1
    field_simp
  have hmem0 : (0 : ℝ) ∈ Icc (-(r ^ 2)) (r ^ 2) := ⟨by linarith, by linarith⟩
  have hmem3 : r ^ 2 / 3 ∈ Icc (-(r ^ 2)) (r ^ 2) := ⟨by linarith, by linarith⟩
  have h1 := (metric_inner_exp_bounds_of_curvature_bound S hS subset_rfl subset_rfl x hsq hmem3
    hmem0 v).2
  have h2 := (metric_inner_exp_bounds_of_curvature_bound S hS subset_rfl subset_rfl x hsq hmem0
    hmem3 v).2
  rw [hexp _ _ (by rw [sub_zero, abs_of_pos (by positivity)])] at h1
  rw [hexp _ _ (by rw [zero_sub, abs_neg, abs_of_pos (by positivity)])] at h2
  exact ⟨h1, h2⟩

/-- **Closed balls about `y` at the time `0` of radius `< r` are compact in the base ball.** -/
theorem isCompact_closedBall_ballSolution_zero (hr : 0 < r)
    (hcpt : IsCompact (closure (riemannianBallOf (g t₀) y r))) {ρ : ℝ} (hρ : ρ < r) :
    IsCompact (riemannianClosedBallOf
      ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric 0)
      (baseBallCenter g t₀ y hr) ρ) := by
  rw [ballSolution_metric_zero hr]
  have hKsub : riemannianClosedBallOf (g t₀) y ρ ⊆ riemannianBallOf (g t₀) y r := fun z hz =>
    lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff hr).2 hρ)
  have hKc : IsCompact (riemannianClosedBallOf (g t₀) y ρ) :=
    hcpt.of_isClosed_subset (Metric.isClosed_riemannianClosedBallOf _ _ _)
      (hKsub.trans subset_closure)
  have hpre : IsCompact ((Subtype.val : baseBall g t₀ y r → N) ⁻¹'
      riemannianClosedBallOf (g t₀) y ρ) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hKc fun z hz => ⟨⟨z, hKsub hz⟩, rfl⟩
  refine hpre.of_isClosed_subset (Metric.isClosed_riemannianClosedBallOf _ _ _) fun z hz => ?_
  exact (riemannianEDistOf_le_restrictOpen (g t₀) (baseBall g t₀ y r) _ z).trans hz

/-- **Closed balls about `y` at the terminal time `r²/3` of radius `R` with `√L R < r` are compact
in the base ball.** -/
theorem isCompact_closedBall_ballSolution (hr : 0 < r)
    (hg : IsRicciFlowOn g (Icc (t₀ - r ^ 2) (t₀ + r ^ 2)))
    (hcpt : IsCompact (closure (riemannianBallOf (g t₀) y r)))
    (hRm : ∀ s ∈ Icc (t₀ - r ^ 2) (t₀ + r ^ 2), ∀ z ∈ riemannianBallOf (g t₀) y r,
      curvDerivNorm 0 (g s) z ≤ (r ^ 2)⁻¹)
    {R : ℝ} (hR : Real.sqrt (distortion (Module.finrank ℝ E)) * R < r) :
    IsCompact (riemannianClosedBallOf
      ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric (r ^ 2 / 3))
      (baseBallCenter g t₀ y hr) R) := by
  have hL : 0 < distortion (Module.finrank ℝ E) := by
    linarith [one_le_distortion (Module.finrank ℝ E)]
  refine (isCompact_closedBall_ballSolution_zero hr hcpt hR).of_isClosed_subset
    (Metric.isClosed_riemannianClosedBallOf _ _ _) fun z hz => ?_
  change riemannianEDistOf _ _ z ≤ _
  calc _ ≤ ENNReal.ofReal (Real.sqrt (distortion (Module.finrank ℝ E))) *
        riemannianEDistOf
          ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric (r ^ 2 / 3))
          (baseBallCenter g t₀ y hr) z :=
        edistOf_le_of_quad _ _ hL (fun x v => (inner_ballSolution_le hr hg hRm x v).2) _ _
    _ ≤ ENNReal.ofReal (Real.sqrt (distortion (Module.finrank ℝ E))) * ENNReal.ofReal R := by
        gcongr
        exact hz
    _ = ENNReal.ofReal (Real.sqrt (distortion (Module.finrank ℝ E)) * R) :=
        (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm

end Bounds

section Volume

variable [NeZero (Module.finrank ℝ E)] {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {t₀ : ℝ}
  {y : N} {r α : ℝ}

/-- **The all-centre volume bound at the terminal time on the base ball**, with the uniform
constant `κ = terminalVolumeConstant n r α`: every centre `x` of the closed ball of radius `r₂/8`
about `y` at the time `r²/3` has `|B(x, r₂/4)| ≥ κ (r₂/4)ⁿ`, `r₂ = terminalRadius n r`. -/
theorem allCentre_volume_ballSolution (hr : 0 < r) (hα : 0 ≤ α)
    (hg : IsRicciFlowOn g (Icc (t₀ - r ^ 2) (t₀ + r ^ 2)))
    (hcpt : IsCompact (closure (riemannianBallOf (g t₀) y r)))
    (hRm : ∀ s ∈ Icc (t₀ - r ^ 2) (t₀ + r ^ 2), ∀ z ∈ riemannianBallOf (g t₀) y r,
      curvDerivNorm 0 (g s) z ≤ (r ^ 2)⁻¹)
    (hvol : ENNReal.ofReal α ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) N (g t₀) (riemannianBallOf (g t₀) y (r / 2)))
    (x : baseBall g t₀ y r)
    (hx : x ∈ riemannianClosedBallOf
      ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric (r ^ 2 / 3))
      (baseBallCenter g t₀ y hr) (terminalRadius (Module.finrank ℝ E) r / 8)) :
    ENNReal.ofReal (terminalVolumeConstant (Module.finrank ℝ E) r α *
        (terminalRadius (Module.finrank ℝ E) r / 4) ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) (baseBall g t₀ y r)
        ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric (r ^ 2 / 3))
        (riemannianBallOf
          ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric (r ^ 2 / 3)) x
          (terminalRadius (Module.finrank ℝ E) r / 4)) := by
  set n := Module.finrank ℝ E with hn
  set L := distortion n with hLdef
  set sL := Real.sqrt L with hsLdef
  set r₂ := terminalRadius n r with hr₂def
  set ρ₁ := r₂ / (2 * sL) with hρ₁def
  set V : ℝ → ℝ := modelVolume (-(r ^ 2)⁻¹) n with hVdef
  set g0 := (ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric 0 with hg0
  set g3 := (ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric (r ^ 2 / 3)
    with hg3
  set c := baseBallCenter g t₀ y hr with hc
  have hK : 0 ≤ (r ^ 2)⁻¹ := by positivity
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hL1 : 1 ≤ L := one_le_distortion n
  have hLpos : 0 < L := by linarith
  have hsL1 : 1 ≤ sL := one_le_sqrt_distortion n
  have hr₂ : 0 < r₂ := terminalRadius_pos n hr
  have hsLr₂ : sL * r₂ = r / 2 := sqrt_distortion_mul_terminalRadius n r
  have hr₂le : r₂ ≤ r / 2 := by nlinarith
  have hρ₁ : 0 < ρ₁ := by positivity
  have hρ₁le : ρ₁ ≤ r / 4 := by
    rw [hρ₁def, div_le_iff₀ (by positivity)]
    nlinarith
  have hsLρ₁ : sL * ρ₁ = r₂ / 2 := by
    rw [hρ₁def]
    field_simp
  -- (A) Bishop–Gromov at the base time, centre `y`, scale `ρ₁`
  have hA := allCentre_volume_of_isCompact_closure (g t₀) y hK hα hρ₁ hρ₁le hcpt
    (fun z hz => hRm t₀ ⟨by nlinarith, by nlinarith⟩ z hz) hvol y
    (by
      change riemannianEDistOf (g t₀) y y ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le)
  -- (B) the base-time ball in the base ball
  have hsubU : riemannianBallOf (g t₀) y ρ₁ ⊆ baseBall g t₀ y r :=
    riemannianBallOf_mono _ _ (by linarith)
  let : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  have hB : riemannianVolumeMeasure 𝓘(ℝ, E) N (g t₀) (riemannianBallOf (g t₀) y ρ₁) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) (baseBall g t₀ y r) g0
        (riemannianBallOf g0 c ρ₁) := by
    rw [hg0, ballSolution_metric_zero hr,
      ← Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset (g t₀)
        (baseBall g t₀ y r) (isOpen_riemannianBallOf _ _ _).measurableSet hsubU]
    exact MeasureTheory.measure_mono fun z hz =>
      Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset (g t₀)
        (baseBall g t₀ y r) c z hsubU hz
  -- (C) from the time `0` to the time `r²/3`
  have hC := Geometry.Measure.riemannianVolumeMeasure_ball_le_of_inner_bounds g0
    g3 hLpos hLpos c ρ₁
    (fun z _ v => (inner_ballSolution_le hr hg hRm z v).2)
    (fun z v => (inner_ballSolution_le hr hg hRm z v).1)
  rw [hsLρ₁] at hC
  -- (D) the single-ball bound at the terminal time
  have hsqrt : 0 < Real.sqrt (L ^ n) := Real.sqrt_pos.2 (pow_pos hLpos n)
  have hD : ENNReal.ofReal (α * (V (r / 8) / V (r / 2)) * (V ρ₁ / V (r / 4)) /
        Real.sqrt (L ^ n)) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) (baseBall g t₀ y r) g3
        (riemannianBallOf g3 c (r₂ / 2)) := by
    rw [ENNReal.ofReal_div_of_pos hsqrt]
    exact ENNReal.div_le_of_le_mul' ((hA.trans hB).trans hC)
  have hα₂ : 0 ≤ α * (V (r / 8) / V (r / 2)) * (V ρ₁ / V (r / 4)) / Real.sqrt (L ^ n) := by
    have hV : ∀ t : ℝ, 0 < t → 0 < V t := fun t ht => modelVolume_neg_pos hK ht
    have := hV (r / 8) (by linarith)
    have := hV (r / 2) (by linarith)
    have := hV ρ₁ hρ₁
    have := hV (r / 4) (by linarith)
    positivity
  -- (E) the all-centre bound at the terminal time
  have hcptT : IsCompact (closure (riemannianBallOf g3 c r₂)) :=
    (isCompact_closedBall_ballSolution hr hg hcpt hRm (R := r₂) (by linarith)).of_isClosed_subset
      isClosed_closure (closure_minimal
        (fun z (hz : riemannianEDistOf _ _ z < _) => (le_of_lt hz : riemannianEDistOf _ _ z ≤ _))
        (Metric.isClosed_riemannianClosedBallOf _ _ _))
  have hE := allCentre_volume_of_isCompact_closure g3 c hK hα₂
    (by positivity : (0 : ℝ) < r₂ / 4) le_rfl hcptT
    (fun z _ => curvDerivNorm_ballSolution_le hr hRm ⟨by linarith, by linarith⟩ z) hD x hx
  -- (F) the constant
  have hpow : (r₂ / 4) ^ n ≠ 0 := pow_ne_zero _ (by positivity)
  have hκ : terminalVolumeConstant n r α * (r₂ / 4) ^ n =
      α * (V (r / 8) / V (r / 2)) * (V ρ₁ / V (r / 4)) / Real.sqrt (L ^ n) *
        (V (r₂ / 8) / V (r₂ / 2)) * (V (r₂ / 4) / V (r₂ / 4)) := by
    unfold terminalVolumeConstant
    exact div_mul_cancel₀ _ hpow
  rw [hκ]
  exact hE

end Volume

end RicciFlow.Geometry.LocalFlowLimitAdapter

end

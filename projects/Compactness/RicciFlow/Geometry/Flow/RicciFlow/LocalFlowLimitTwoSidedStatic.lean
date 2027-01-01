/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapter
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterBishopGromov
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.KcanVolumeChain_O14
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-!
# The base-time stage of the pointed limit `P′` in the proof of Theorem 9.24

Bamler, *Compactness theory of the space of super Ricci flows*, proof of Theorem 9.24
(TeX l.6240–6242), takes a pointed limit `P′` of incomplete Ricci flows on the parabolic
neighbourhoods `P°(x_i; D, -T⁻, T⁺)`. Following scout S-PP, one two-sided, full-radius stage of
`P′` is built from DifferentialGeometry's local engines: a static extraction at the **base time**
(no loss of radius, no completeness), then a forward and a backward extraction in time. This file
is the first part, the **static base-time stage**; it is not Hamilton's compactness theorem as
printed, and DifferentialGeometry is only called.

The static engine is DifferentialGeometry's
`CheegerGromovCompactness.exists_finite_pointed_metric_convergence_of_compact_balls`
(module `…/Pointed/Compactness/LocalMetricExtension`). It needs, at one time and on connected
manifolds: a compact closed ball, bounds on all derivatives of the curvature on a smaller closed
ball, a curvature bound, and a lower bound on the volume of small balls about every centre of the
capture ball. All of them are derived here, at the base time `0`, from Bamler-type data: a smooth
Ricci flow with backward room `[-τ, 0]`, relatively compact balls of every radius `< D`, `|Rm| ≤ C`
on the base ball `B_{g(0)}(y, D)`, and `vol B_{g(0)}(y, D) ≥ c > 0`.

## Main results

- `curvDerivNorm_le_shiJetConst`: **Shi's estimate recentred.** At any time `t` and point `z`
  whose closed `g(t)`-ball of radius `ρ` is compact, with `|Rm| ≤ K` on that ball over
  `[t - τ, t]`, `|∇^m Rm|(z, t) ≤ shiJetConst n m K τ ρ` (`n = dim E`). This is
  DifferentialGeometry's `PDE.RicciFlow.shi_curvDerivNorm_on_terminal_ball` centred at `z` itself.
- `ofReal_chainVolumeConst_le_volume_ball`: **the volume bound at every centre.** From
  `vol B(y, D) ≥ c` and `|Rm| ≤ C` on the relatively compact balls `B(y, D')`, `D' < D`, every
  `x ∈ B̄(y, r)` has `vol B(x, h) ≥ chainVolumeConst (dim E) C D h n · c` when `r < (n + 1) h`
  and `(n + 4) h < D` (`n + 1` steps of length `h`). The ball volume is moved from `B(y, D)` to
  `B(y, h)` by DifferentialGeometry's local Bishop–Gromov ratio
  `GC.LongTime.Ch12.ballVolume_ratio_of_isCompact_O14` and continuity of the measure from below,
  and then to `B(x, h)` by DifferentialGeometry's multi-step Bishop–Gromov chain
  `GC.LongTime.Ch12.ballVolume_chain_O14`. This covers `r` close to `D`.
- `exists_baseTime_stage`: **the static stage.** A subsequence, a limit manifold `Q`, a relatively
  compact open `V ∋ q`, partial diffeomorphisms `Φ k` into the connected components of the base
  points, sending `q` to the base point, capturing the closed `r`-ball of the base-time metric and
  sending `closure V` into the open `R`-ball, and the pull-backs of the base-time metrics converging
  to the limit metric in `C^∞` on compact subsets of `V`.
- `exists_baseTime_stage_of_totalVolume`: the same under the hypotheses of the S-PP probe (flows
  on `(-Tm, Tp)`, every point within distance `D`, global `|Rm| ≤ C`, total volume `≥ c`).
- The **strong stage** `exists_baseTime_stage_uniform` (module
  `LocalFlowLimitTwoSidedStaticUniform`) has the same hypotheses and conclusion plus the uniform
  two-sided bound `(1 - ε) gQ ≤ G k ≤ (1 + ε) gQ` on all of `V`, eventually for every `ε > 0`
  (review R-B1A1, F1); the later extraction steps need it.
-/

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The explicit bound of DifferentialGeometry's Shi estimate
`PDE.RicciFlow.shi_curvDerivNorm_on_terminal_ball` on `|∇^m Rm|` at the terminal time of a window
of length `τ`, under `|Rm| ≤ K` on a compact closed ball of radius `ρ` at the terminal time, in
dimension `n`. -/
def shiJetConst (n m : ℕ) (K τ ρ : ℝ) : ℝ :=
  shiLocalUniformBound n m (K * (τ / 4))
      ((ρ / (4 * Real.exp ((n : ℝ) ^ 2 * K * τ))) * Real.sqrt K /
        (4 * Real.exp ((n : ℝ) ^ 2 * K * (τ / 4)))) * K / Real.sqrt (τ / 4) ^ m

/-- The volume constant of the Bishop–Gromov chain: `N + 1` steps of DifferentialGeometry's chain
constant `GC.LongTime.Ch12.chainConst_O14` at scale `h`, times the Bishop–Gromov ratio between the
radii `h` and `D`, for `Ric ≥ -(n - 1) C`. -/
def chainVolumeConst (n : ℕ) (C D h : ℝ) (N : ℕ) : ℝ :=
  GC.LongTime.Ch12.chainConst_O14 n (Real.sqrt C) h ^ (N + 1) *
    (Real.exp (-(Real.sqrt C * ((n - 1 : ℕ) : ℝ) * D)) * (h / (2 * D)) ^ n)

/-- The chain volume constant is positive. -/
theorem chainVolumeConst_pos (n : ℕ) {C D h : ℝ} (hD : 0 < D) (hh : 0 < h) (N : ℕ) :
    0 < chainVolumeConst n C D h N := by
  have := GC.LongTime.Ch12.chainConst_pos_O14 n (Real.sqrt C) h
  unfold chainVolumeConst
  positivity

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Single

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- **Shi's estimate recentred at a point** (DifferentialGeometry's
`PDE.RicciFlow.shi_curvDerivNorm_on_terminal_ball`, centred at `z`). Let `g` be a smooth Ricci flow
on `[t - τ, t]`, `τ > 0`, let the closed `g(t)`-ball of radius `ρ > 0` about `z` be compact and
`|Rm| ≤ K` (`K > 0`) on it at every time of `[t - τ, t]`. Then
`|∇^m Rm_{g(t)}|(z) ≤ shiJetConst n m K τ ρ`, `n = dim E`. No completeness is assumed. -/
theorem curvDerivNorm_le_shiJetConst {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {t τ K ρ : ℝ} (hτ : 0 < τ) (hK : 0 < K) (hρ : 0 < ρ)
    (hg : IsRicciFlowOn g (Icc (t - τ) t)) (z : N)
    (hcompact : IsCompact (riemannianClosedBallOf (g t) z ρ))
    (hcurv : ∀ σ ∈ Icc (t - τ) t, ∀ w ∈ riemannianClosedBallOf (g t) z ρ,
      curvDerivNorm 0 (g σ) w ≤ K) (m : ℕ) :
    curvDerivNorm m (g t) z ≤ shiJetConst (Module.finrank ℝ E) m K τ ρ := by
  have hab : t - τ < t := by linarith
  have hshi := shi_curvDerivNorm_on_terminal_ball
    (toSolutionOn g (RealTimeInterval.closed (t - τ) t hab.le))
    (hg.isSolutionOn_closed hab subset_rfl) hab hK hρ subset_rfl subset_rfl z hcompact
    (fun σ hσ w hw => curvDerivNormSq_le_sq (hcurv σ hσ w hw))
  simp only [sub_sub_cancel] at hshi
  have hz : z ∈ riemannianClosedBallOf (g t) z (ρ / 4) := by
    change riemannianEDistOf (g t) z z ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  exact hshi m t ⟨by linarith, le_rfl⟩ z hz

omit [SigmaCompactSpace N] in
/-- Under relatively compact balls of every radius `< D`, the closed ball of radius `ρ ∈ [0, D)`
is compact. -/
theorem isCompact_riemannianClosedBallOf_of_lt (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (y : N)
    {D ρ : ℝ} (hcpt : ∀ D' < D, IsCompact (closure (riemannianBallOf g y D'))) (hρ : 0 ≤ ρ)
    (hρD : ρ < D) : IsCompact (riemannianClosedBallOf g y ρ) :=
  (hcpt ((ρ + D) / 2) (by linarith)).of_isClosed_subset
    (Geometry.Metric.isClosed_riemannianClosedBallOf g y ρ) fun _ hz => subset_closure
      (lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))

variable [NeZero (Module.finrank ℝ E)]

/-- **The volume of small balls about every centre of `B̄(y, r)`, from the volume of `B(y, D)`.**
Let the balls `B_g(y, D')`, `D' < D`, be relatively compact, `|Rm_g| ≤ C` (`C ≥ 0`) on `B_g(y, D)`,
and `vol B_g(y, D) ≥ c`. Let `h > 0` and a number of steps `n : ℕ` with `r < (n + 1) h` and
`(n + 4) h < D`. Then every `x ∈ B̄_g(y, r)` has
`vol B_g(x, h) ≥ chainVolumeConst (dim E) C D h n · c`.

The volume is first moved from `B(y, D)` to `B(y, h)`: DifferentialGeometry's local Bishop–Gromov
ratio `GC.LongTime.Ch12.ballVolume_ratio_of_isCompact_O14` on the compact balls `B̄(y, ρ)`,
`ρ < D`, and continuity of the measure from below (the ball `B(y, D)` itself need not be relatively
compact). It is then moved from `y` to `x` by DifferentialGeometry's Bishop–Gromov chain
`GC.LongTime.Ch12.ballVolume_chain_O14` with `n + 1` steps of length `h`, inside the compact ball
`B̄(y, (n + 4) h)`. -/
theorem ofReal_chainVolumeConst_le_volume_ball (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (y : N)
    {C c D h r : ℝ} (n : ℕ) (hC : 0 ≤ C) (hh : 0 < h) (hrn : r < (n + 1) * h)
    (hnD : (n + 4) * h < D)
    (hcpt : ∀ D' < D, IsCompact (closure (riemannianBallOf g y D')))
    (hRm : ∀ z ∈ riemannianBallOf g y D, curvDerivNorm 0 g z ≤ C)
    (hvol : ENNReal.ofReal c ≤ riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g y D))
    {x : N} (hx : x ∈ riemannianClosedBallOf g y r) :
    ENNReal.ofReal (chainVolumeConst (Module.finrank ℝ E) C D h n * c) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g x h) := by
  set d := Module.finrank ℝ E with hd
  set q := Real.sqrt C with hqdef
  have hq : 0 ≤ q := Real.sqrt_nonneg C
  have hq2 : q ^ 2 = C := Real.sq_sqrt hC
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hhD : h < D := by nlinarith
  have hD : 0 < D := hh.trans hhD
  have hRic : ∀ z ∈ riemannianBallOf g y D, ∀ v : TangentSpace 𝓘(ℝ, E) z,
      -(((d - 1 : ℕ) : ℝ) * q ^ 2) * g.inner z v v ≤ ricciTensor g z v v := by
    intro z hz v
    have h1 := ricciBoundedBelowOn_of_curvDerivNorm_le hRm z hz v
    rw [hq2]
    linarith
  -- from `B(y, ρ)`, `h ≤ ρ < D`, to `B(y, h)`, with an `ρ`-uniform constant
  set A : ℝ := Real.exp (-(q * ((d - 1 : ℕ) : ℝ) * D)) * (h / (2 * D)) ^ d with hA
  have hA0 : 0 ≤ A := by positivity
  have hstepA : ∀ ρ, h ≤ ρ → ρ < D →
      ENNReal.ofReal A * riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g y ρ) ≤
        riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g y h) := by
    intro ρ hhρ hρD
    have hρ : 0 < ρ := hh.trans_le hhρ
    have hrat := GC.LongTime.Ch12.ballVolume_ratio_of_isCompact_O14 g y hq hh hhρ
      (isCompact_riemannianClosedBallOf_of_lt g y hcpt hρ.le hρD)
      (fun z hz v => hRic z (riemannianBallOf_mono g y hρD.le hz) v)
    refine le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le) hrat
    have hqd : 0 ≤ q * ((d - 1 : ℕ) : ℝ) := by positivity
    have h1 : Real.exp (-(q * ((d - 1 : ℕ) : ℝ) * D)) ≤
        Real.exp (-(q * ((d - 1 : ℕ) : ℝ) * ρ)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hρD.le hqd))
    have h2 : (h / (2 * D)) ^ d ≤ (h / (2 * ρ)) ^ d :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hh.le (by positivity) (by linarith)) d
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  -- continuity from below: from all `ρ < D` to `B(y, D)`
  have hstepB : ENNReal.ofReal A *
      riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g y D) ≤
        riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g y h) := by
    set s : ℕ → Set N := fun j => riemannianBallOf g y (D - (D - h) / ((j : ℝ) + 1)) with hs
    have hDh : 0 < D - h := by linarith
    have hmono : Monotone s := by
      intro j j' hjj'
      apply riemannianBallOf_mono
      have hj : ((j : ℝ) + 1) ≤ (j' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjj' 1
      have : (D - h) / ((j' : ℝ) + 1) ≤ (D - h) / ((j : ℝ) + 1) :=
        div_le_div_of_nonneg_left hDh.le (by positivity) hj
      linarith
    have hU : riemannianBallOf g y D = ⋃ j, s j := by
      ext z
      constructor
      · intro hz
        change riemannianEDistOf g y z < ENNReal.ofReal D at hz
        have hne : riemannianEDistOf g y z ≠ ⊤ := ne_top_of_lt hz
        have hlt : (riemannianEDistOf g y z).toReal < D := ENNReal.toReal_lt_of_lt_ofReal hz
        set e := D - (riemannianEDistOf g y z).toReal with he
        have he0 : 0 < e := by linarith
        obtain ⟨j, hj⟩ := exists_nat_gt ((D - h) / e)
        have h1 : (D - h) / ((j : ℝ) + 1) < e := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ he0).1 (hj.trans (lt_add_one (j : ℝ)))
          linarith
        refine mem_iUnion.2 ⟨j, ?_⟩
        change riemannianEDistOf g y z < ENNReal.ofReal _
        rw [← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a :=
          riemannianEDistOf g y z)])).2 (by linarith)
      · intro hz
        obtain ⟨j, hj⟩ := mem_iUnion.1 hz
        refine riemannianBallOf_mono g y ?_ hj
        have : 0 ≤ (D - h) / ((j : ℝ) + 1) := by positivity
        linarith
    rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
    refine iSup_le fun j => hstepA _ ?_ ?_
    · have : (D - h) / ((j : ℝ) + 1) ≤ D - h :=
        div_le_self hDh.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      linarith
    · have : 0 < (D - h) / ((j : ℝ) + 1) := by positivity
      linarith
  -- the chain from `y` to `x`
  have hchain := GC.LongTime.Ch12.ballVolume_chain_O14 g y hq hh n
    (isCompact_riemannianClosedBallOf_of_lt g y hcpt (by positivity) hnD)
    (fun z hz v => hRic z (riemannianBallOf_mono g y hnD.le hz) v) n le_rfl x
    (lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hrn))
  have hX : 0 ≤ GC.LongTime.Ch12.chainConst_O14 d q h ^ (n + 1) :=
    pow_nonneg (GC.LongTime.Ch12.chainConst_pos_O14 d q h).le _
  have hcv : chainVolumeConst d C D h n = GC.LongTime.Ch12.chainConst_O14 d q h ^ (n + 1) * A :=
    rfl
  calc ENNReal.ofReal (chainVolumeConst d C D h n * c)
      = ENNReal.ofReal (GC.LongTime.Ch12.chainConst_O14 d q h ^ (n + 1)) *
          (ENNReal.ofReal A * ENNReal.ofReal c) := by
        rw [hcv, ENNReal.ofReal_mul (mul_nonneg hX hA0), ENNReal.ofReal_mul hX, mul_assoc]
    _ ≤ ENNReal.ofReal (GC.LongTime.Ch12.chainConst_O14 d q h ^ (n + 1)) *
          (ENNReal.ofReal A * riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g y D)) := by
        gcongr
    _ ≤ ENNReal.ofReal (GC.LongTime.Ch12.chainConst_O14 d q h ^ (n + 1)) *
          riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g y h) := by
        gcongr
    _ ≤ riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g x h) := hchain

end Single

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

/-- **The static base-time stage of `P′`** (proof of Bamler's Theorem 9.24, TeX l.6240–6242, in the
one-stage form of scout S-PP). Let `g i` be smooth Ricci flows on `[-τ, 0]`, `τ > 0`, on Hausdorff
σ-compact manifolds `M i` modelled on `E` (`n = dim E ≥ 1`), with base points `y i`, such that for
every `i`
- the balls `B_{g_i(0)}(y_i, D')`, `D' < D`, are relatively compact,
- `|Rm_{g_i(σ)}| ≤ C` on `B_{g_i(0)}(y_i, D)` for `σ ∈ [-τ, 0]`, and
- `vol B_{g_i(0)}(y_i, D) ≥ c > 0`.

Let `0 ≤ r < R < D`. Then there are a subsequence `phi`, a limit manifold `Q` (Hausdorff, second
countable, modelled on `E`) with metric `gQ`, a relatively compact open `V ∋ q`, partial
diffeomorphisms `Φ k` from `Q` into the connected component of `y (phi k)` whose sources contain
`closure V` and which send `q` to `y (phi k)`, such that the image of `V` contains the closed
`r`-ball of `g_{phi k}(0)`, the image of `closure V` lies in the open `R`-ball, and the pull-backs
`G k = Φ k^* g_{phi k}(0)` on `V` converge to `gQ` in `C^∞` on compact subsets of `V`.

The engine is DifferentialGeometry's
`CheegerGromovCompactness.exists_finite_pointed_metric_convergence_of_compact_balls`, run on the
connected components of the base points. Its hypotheses are supplied at the base time by
`curvDerivNorm_le_shiJetConst` (all derivatives of the curvature, using the backward room
`[-τ, 0]`) and `ofReal_chainVolumeConst_le_volume_ball` (the volume of small balls about every
centre of the capture ball). There is no loss of radius. -/
theorem exists_baseTime_stage [NeZero (Module.finrank ℝ E)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (y : ∀ i, M i)
    {τ D C c r R : ℝ} (hτ : 0 < τ) (hg : ∀ i, IsRicciFlowOn (g i) (Icc (-τ) 0))
    (hcpt : ∀ i, ∀ D' < D, IsCompact (closure (riemannianBallOf (g i 0) (y i) D')))
    (hRm : ∀ i, ∀ σ ∈ Icc (-τ) 0, ∀ z ∈ riemannianBallOf (g i 0) (y i) D,
      curvDerivNorm 0 (g i σ) z ≤ C)
    (hc : 0 < c) (hvol : ∀ i, ENNReal.ofReal c ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i 0) (riemannianBallOf (g i 0) (y i) D))
    (hr : 0 ≤ r) (hrR : r < R) (hRD : R < D) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∃ Q : Type, ∃ top : TopologicalSpace Q, letI := top
      ∃ charts : ChartedSpace E Q, letI := charts
      ∃ hman : IsManifold 𝓘(ℝ, E) ∞ Q, letI := hman
      ∃ hT2 : T2Space Q, letI := hT2
      ∃ hsc : SecondCountableTopology Q, letI := hsc
      ∃ (gQ : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (V : Opens Q) (q : Q)
        (Φ : ∀ k, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q
          (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k))) ∞)
        (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) V),
        IsCompact (closure (V : Set Q)) ∧ q ∈ V ∧
        (∀ k, closure (V : Set Q) ⊆ (Φ k).source) ∧
        (∀ k, ((Φ k q : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k))) : M (phi k)) =
          y (phi k)) ∧
        (∀ k, riemannianClosedBallOf (g (phi k) 0) (y (phi k)) r ⊆
          Subtype.val '' (Φ k '' (V : Set Q))) ∧
        (∀ k, Subtype.val '' (Φ k '' closure (V : Set Q)) ⊆
          riemannianBallOf (g (phi k) 0) (y (phi k)) R) ∧
        (∀ k (x : V) (v w : TangentSpace 𝓘(ℝ, E) x), (G k).inner x v w =
          ((g (phi k) 0).restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k)))).inner
            (Φ k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) w)) ∧
        MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) := by
  set n := Module.finrank ℝ E with hn
  set Cp := max C 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have hCCp : C ≤ Cp := le_max_left _ _
  have hD : 0 < D := by linarith
  -- the scale of the static engine and of the volume chain
  set ε := min (min (R - r) ((D - r) / 5)) (min 1 (1 / (Cp + 1))) with hε
  have hε0 : 0 < ε :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min one_pos (by positivity))
  have hεR : ε ≤ R - r := (min_le_left _ _).trans (min_le_left _ _)
  have hεD : ε ≤ (D - r) / 5 := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεC : ε ≤ 1 / (Cp + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hac : ε ^ 4 * Cp ^ 2 ≤ 1 := by
    have h0 : ε * (Cp + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hεC
    have h1 : ε ^ 2 * Cp ≤ 1 := by nlinarith
    have h2 : 0 ≤ ε ^ 2 * Cp := by positivity
    nlinarith
  -- the length of the chain
  set N := ⌊r / ε⌋₊ with hN
  have hrN : r < (N + 1) * ε := by
    have := Nat.lt_floor_add_one (r / ε)
    rwa [div_lt_iff₀ hε0] at this
  have hND : (N + 4) * ε < D := by
    have h1 : (N : ℝ) ≤ r / ε := Nat.floor_le (div_nonneg hr hε0.le)
    have h2 : (N : ℝ) * ε ≤ r := by rwa [le_div_iff₀ hε0] at h1
    nlinarith
  -- the volume constant of the engine
  set κ := chainVolumeConst n Cp D ε N * c / ε ^ n with hκ
  have hκ0 : 0 < κ := div_pos (mul_pos (chainVolumeConst_pos n hD hε0 N) hc) (pow_pos hε0 n)
  have hκε : κ * ε ^ n = chainVolumeConst n Cp D ε N * c := by
    rw [hκ]
    field_simp
  -- the pointed sequence at the base time and its connected components
  let X0 := pointedSeq (fun i => g i 0) y
  let X := X0.connectedComponent
  have hconn : ∀ i, ConnectedSpace (X.obj i).M := fun i =>
    (X0.obj i).connectedComponent_connected
  have hcompact : ∀ᶠ i in atTop,
      IsCompact (riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint ((R + D) / 2)) :=
    Eventually.of_forall fun i => (X0.obj i).isCompact_closedBall_connectedComponent _
      (isCompact_riemannianClosedBallOf_of_lt (g i 0) (y i) (hcpt i) (by linarith) (by linarith))
  -- all derivatives of the curvature on `B̄(y, R)`, by Shi's estimate recentred
  have hjets : ∀ p : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ i in atTop,
      HasLocalCurvDerivBound (X.obj i) (X.obj i).basepoint R p C' := by
    intro p
    refine ⟨max (shiJetConst n p (max C 1) τ ((D - R) / 2)) 0, le_max_right _ _,
      Eventually.of_forall fun i => HasLocalCurvDerivBound.connectedComponent ?_⟩
    intro x hx
    change riemannianEDistOf (g i 0) (y i) x ≤ ENNReal.ofReal R at hx
    change curvDerivNorm p (g i 0) x ≤ _
    have hsub : riemannianClosedBallOf (g i 0) x ((D - R) / 2) ⊆
        riemannianClosedBallOf (g i 0) (y i) (R + (D - R) / 2) := by
      intro w hw
      change riemannianEDistOf (g i 0) (y i) w ≤ _
      calc riemannianEDistOf (g i 0) (y i) w
          ≤ riemannianEDistOf (g i 0) (y i) x + riemannianEDistOf (g i 0) x w :=
            riemannianEDistOf_triangle _ _ _ _
        _ ≤ ENNReal.ofReal R + ENNReal.ofReal ((D - R) / 2) := add_le_add hx hw
        _ = ENNReal.ofReal (R + (D - R) / 2) :=
            (ENNReal.ofReal_add (by linarith) (by linarith)).symm
    have hball : riemannianClosedBallOf (g i 0) (y i) (R + (D - R) / 2) ⊆
        riemannianBallOf (g i 0) (y i) D := fun w hw =>
      lt_of_le_of_lt hw ((ENNReal.ofReal_lt_ofReal_iff hD).2 (by linarith))
    have hg0 : IsRicciFlowOn (g i) (Icc (0 - τ) 0) := by
      rw [zero_sub]
      exact hg i
    refine (curvDerivNorm_le_shiJetConst hτ (lt_of_lt_of_le one_pos (le_max_right C 1))
      (by linarith) hg0 x ((isCompact_riemannianClosedBallOf_of_lt (g i 0) (y i) (hcpt i)
        (by linarith) (by linarith)).of_isClosed_subset
        (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) hsub) ?_ p).trans
      (le_max_left _ _)
    intro σ hσ w hw
    rw [zero_sub] at hσ
    exact (hRm i σ hσ w (hball (hsub hw))).trans (le_max_left C 1)
  -- the curvature bound on `B̄(y, R)`
  have hcurv : ∀ᶠ i in atTop, HasLocalCurvDerivBound (X.obj i) (X.obj i).basepoint R 0 Cp :=
    Eventually.of_forall fun i => HasLocalCurvDerivBound.connectedComponent fun x hx =>
      (hRm i 0 ⟨by linarith, le_rfl⟩ x
        (lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff hD).2 hRD))).trans hCCp
  -- the volume of small balls about every centre of `B̄(y, r)`
  have hvolX : ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj i).metric
      (X.obj i).basepoint r, ENNReal.ofReal (κ * ε ^ n) ≤
        riemannianVolumeMeasure 𝓘(ℝ, E) (X.obj i).M (X.obj i).metric
          (riemannianBallOf (X.obj i).metric x ε) := by
    refine Eventually.of_forall fun i x hx => ?_
    have hx' := (Set.ext_iff.mp ((X0.obj i).connectedComponent_closedBall r) x).mp hx
    rw [hκε]
    refine le_of_le_of_eq ?_ ((X0.obj i).connectedComponent_ball_volume x ε).symm
    exact ofReal_chainVolumeConst_le_volume_ball (g i 0) (y i) N hCp0 hε0 hrN hND (hcpt i)
      (fun z hz => (hRm i 0 ⟨by linarith, le_rfl⟩ z hz).trans hCCp) (hvol i) hx'
  obtain ⟨phi, hphi, Q, top, charts, hman, hT2, hsc, gQ, V, q, Φ, G, hV, hq, hsource, hbase,
      hcapture, himage, hmetric, hconv⟩ :=
    exists_finite_pointed_metric_convergence_of_compact_balls X hconn hr hrR
      (show R < (R + D) / 2 by linarith) hε0 (by linarith : r + ε ≤ R) hκ0 hac hcompact hjets
      hcurv hvolX
  let := top
  let := charts
  let := hman
  let := hT2
  let := hsc
  refine ⟨phi, hphi, Q, top, charts, hman, hT2, hsc, gQ, V, q, Φ, G, hV, hq, hsource,
    fun k => congrArg Subtype.val (hbase k), fun k z hz => ?_, fun k => ?_, hmetric, hconv⟩
  · have hzU : z ∈ connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k)) :=
      mem_connectedComponentOpen_of_mem_closedBall _ _ hz
    obtain ⟨w, hw, hwz⟩ := hcapture k
      ((Set.ext_iff.mp ((X0.obj (phi k)).connectedComponent_closedBall r) ⟨z, hzU⟩).mpr hz)
    exact ⟨⟨z, hzU⟩, ⟨w, hw, hwz⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h := himage k hz
    change riemannianEDistOf ((g (phi k) 0).restrictOpen
      (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k)))) ⟨y (phi k), mem_connectedComponent⟩
        z < ENNReal.ofReal R at h
    rw [riemannianEDistOf_restrictOpen_of_isClosed _ _ isClosed_connectedComponent] at h
    exact h

/-- **The static base-time stage under the hypotheses of the S-PP probe**: smooth Ricci flows on
`(-Tm, Tp)` with `Tm, Tp > 0`, every point within `g_i(0)`-distance `D` of `y_i`, relatively compact
balls of every radius `< D`, `|Rm| ≤ C` everywhere on the window, and total volume `≥ c > 0`. These
imply the hypotheses of `exists_baseTime_stage` (with `τ = Tm/2`; the ball `B(y_i, D)` is all of
`M i`), whose conclusion is kept unchanged. -/
theorem exists_baseTime_stage_of_totalVolume [NeZero (Module.finrank ℝ E)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (y : ∀ i, M i)
    {Tm Tp D C c r R : ℝ} (hTm : 0 < Tm) (hTp : 0 < Tp)
    (hg : ∀ i, IsRicciFlowOn (g i) (Ioo (-Tm) Tp))
    (hball : ∀ i (z : M i), riemannianEDistOf (g i 0) (y i) z < ENNReal.ofReal D)
    (hcpt : ∀ i, ∀ D' < D, IsCompact (closure (riemannianBallOf (g i 0) (y i) D')))
    (hRm : ∀ i, ∀ σ ∈ Ioo (-Tm) Tp, ∀ z, curvDerivNorm 0 (g i σ) z ≤ C)
    (hc : 0 < c)
    (hvol : ∀ i, ENNReal.ofReal c ≤ riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i 0) univ)
    (hr : 0 ≤ r) (hrR : r < R) (hRD : R < D) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∃ Q : Type, ∃ top : TopologicalSpace Q, letI := top
      ∃ charts : ChartedSpace E Q, letI := charts
      ∃ hman : IsManifold 𝓘(ℝ, E) ∞ Q, letI := hman
      ∃ hT2 : T2Space Q, letI := hT2
      ∃ hsc : SecondCountableTopology Q, letI := hsc
      ∃ (gQ : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (V : Opens Q) (q : Q)
        (Φ : ∀ k, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q
          (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k))) ∞)
        (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) V),
        IsCompact (closure (V : Set Q)) ∧ q ∈ V ∧
        (∀ k, closure (V : Set Q) ⊆ (Φ k).source) ∧
        (∀ k, ((Φ k q : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k))) : M (phi k)) =
          y (phi k)) ∧
        (∀ k, riemannianClosedBallOf (g (phi k) 0) (y (phi k)) r ⊆
          Subtype.val '' (Φ k '' (V : Set Q))) ∧
        (∀ k, Subtype.val '' (Φ k '' closure (V : Set Q)) ⊆
          riemannianBallOf (g (phi k) 0) (y (phi k)) R) ∧
        (∀ k (x : V) (v w : TangentSpace 𝓘(ℝ, E) x), (G k).inner x v w =
          ((g (phi k) 0).restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k)))).inner
            (Φ k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) w)) ∧
        MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) := by
  have hsub : Icc (-(Tm / 2)) 0 ⊆ Ioo (-Tm) Tp := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have huniv : ∀ i, riemannianBallOf (g i 0) (y i) D = univ := fun i =>
    eq_univ_of_forall (hball i)
  exact exists_baseTime_stage g y (τ := Tm / 2) (by positivity) (fun i => (hg i).mono hsub) hcpt
    (fun i σ hσ z _ => hRm i σ (hsub hσ) z) hc (fun i => (huniv i).symm ▸ hvol i) hr hrR hRD

end RicciFlow.Geometry.LocalFlowLimitAdapter

end

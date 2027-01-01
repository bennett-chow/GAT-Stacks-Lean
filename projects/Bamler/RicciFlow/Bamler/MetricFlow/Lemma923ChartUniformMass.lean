/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceDensityPositivity
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformRealization

/-!
# UC3: the forward-mass step of the uniform chart clause

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`), Claim 9.23.2 (arXiv v2 `synthflow31-arxiv-2.tex`,
l.5540–5592): the limit `v'` of the pulled-back conjugate heat densities is positive on a
parabolic neighbourhood of `(t(x_∞), x_∞)` that reaches a time `t'' > t(x_∞)`; the paper gets
`t'' - t(x_∞) ≥ c(α) r_*²` "by standard parabolic derivative estimates" from the density lower
bound `α`.

This file is UC3 of the L7-W plan (the project notes §2.2, checkpoint UC-C), towards the
uniform chart clause `UniformChartAt`. It replaces the qualitative shrink in time of CP-M.4
(`Realization.exists_shrink_restrict_massPos`, whose upper end `b` comes from the compactness
argument of `LocalFlowLimit.exists_pos_of_density_limit_pos` and depends on the subsequence) by a
forward time that depends only on data fixed before the subsequence. It uses neither `α` nor
Lemma 9.15(a), which is not formalized.

## Main results

- `Lemma923Map.forwardMassTime`, `forwardMassTime_pos`, `forwardMassTime_spec`: the forward time
  `min (c' ρb²/2) (min (m ρ²/(4 (H + 1))) (ρb²/(8 (C' + 1)²)))`, where
  `(c', C') = centreConsts H` are the constants of Proposition 9.16(b) in chart form, and the three
  constraints of the forward step it guarantees.
- `Lemma923Map.forwardMassRadius`, `forwardMassRadius_pos`: the radius
  `uniformStageBallRadius n r / (4 L)`, `L = distortion n`, of the mass bound S4X.
- `Realization.mem_image_slice_of_ofReal_lt_kernel`: steps 2–4 at one stage.
- `Realization.ofReal_half_le_measure_image_slice`: steps 1–4 at one stage (forward mass `m/2`).
- `Realization.exists_pos_density_limit_forward_of_stage`: UC3 for a realization of any local flow
  limit with the stage controls of UC6 (the engine of the next two results).
- `Realization.exists_pos_density_limit_forward` (**UC3**): for a realization of a local flow
  limit of chart flows, with `M'` and the room of UC-B's realization
  (`exists_chartRealization_of_chartFlows_uniformShape`) and the mass input of `X^∞`, the density
  limit `v(Δ, ·)` is positive at a point of the compact set `closure M' ∩ C(c)` (`C(c)` the
  connected component of the centre `c`), for EVERY `Δ ∈ (0, forwardMassTime …]` with
  `t(x_∞) + Δ < hi`.
- `Realization.density_limit_pos_forward` (**UC3 with the strong maximum principle**): `v > 0` on
  `((s + t)/2, Δ] × C(c)`, the hypothesis `hpos` of CP-M.4 with `O = C(c)` (open and closed).
- `Realization.exists_pos_density_limit_forward_of_stageMass`,
  `Realization.density_limit_pos_forward_of_stageMass` (the `r_*(α)` lane, RS-D0): the same two
  results with the mass input of `X^∞` replaced by a stage mass bound, which the density bound
  `α` of the `r_*(α)` clause provides (RS-C).

## The forward-mass argument

Let `T = t(x_∞)` and `w₁ = T + Δ`. Take a good time `w₀ ∈ (T - Δ, T)` close to `T`, so that
`Δ < w₁ - w₀ < 2Δ`, and a large stage `k`; `x_k(w) = φ_{k,w}(c)`.

1. S4X (`Realization.exists_eventually_le_measure_ball_slice_center_of_le`) gives
   `m ≤ μ_{w₀}(B)`, `B = B(x_k(w₀), ρ)`. The reproduction formula
   (`ConjugateHeatFlow.reproduction`) gives `μ_{w₀}(B) = ∫ ν_{z;w₀}(B) dμ_{w₁}(z)`, which is at
   most `μ_{w₁}(G) + m/2` for every `G` containing `{z | ν_{z;w₀}(B) > m/2}`.
2. Let `ν_{z;w₀}(B) > m/2` and let `z*` be an `H`-centre of `z` at `w₀`. Chebyshev
   (`MetricFlow.kernel_compl_ball_le_of_isHCenter`) gives
   `ν_{z;w₀}(B(z*, ρ)ᶜ) ≤ H (w₁ - w₀)/ρ² ≤ m/2`, so `B(z*, ρ)` meets `B` and
   `d(z*, x_k(w₀)) < 2ρ`.
3. At the intrinsic time `w₀`, `Realization.ball_slice_subset_image` gives `z* = φ_{k,w₀}(q*)`
   with `d_{g_k(w₀)}(c, q*) < 2ρ`; hence `q* ∈ M'` (UC6, stage form).
4. Proposition 9.16(b) in chart form (`centreConsts_spec`), at the chart point of `q*` with the
   room and the curvature bound of the realization at `q*`, gives `z = φ_{k,w₁}(q)` with
   `d_{g_k(w₁)}(q*, q) ≤ C' √(w₁ - w₀)`. The stage distortion (`ChartFlowLimit.inner_pullback_le`,
   factor `L = distortion n`) gives `d_{g_k(w₁)}(c, q) ≤ L · 2ρ + C' √(w₁ - w₀) < ρb`. So `q ∈ M'`,
   and `q ∈ C(c)` because Riemannian balls are path-connected (`isPathConnected_riemannianBallOf`).
   Hence `μ_{w₁}(φ_{k,w₁}(K)) ≥ m/2` for the compact set `K = closure M' ∩ C(c)`.
5. By `hemb` and `hν`, `μ_{w₁}(φ_{k,w₁}(K)) = ∫_K u_k(w₁ - τ_k) dvol_{g_k(w₁)}`. If `v(Δ, ·) ≤ 0`
   on `K`, the convergence at the moving stage `w₁ - τ_k → Δ` and the volume comparison bound this
   integral by `ε √(2ⁿ) vol_{g'_Δ}(K) < m/2` for large `k`, as in IC-72's S5
   (`Realization.exists_pos_density_limit`): a contradiction.

## Uniformity

Every constant of the conclusion of `exists_pos_density_limit_forward` is a named function of data
fixed before the subsequence: `H`; the dimension `n` (finitely valued along the subsequences,
`n ≤ ⌊H/4⌋`) and the chart scale `r`, through `ρb = uniformStageBallRadius n r`,
`L = distortion n` and `forwardMassRadius n r`; and the mass `m` of S4X, which comes from `X^∞`
alone (`MetricFlowPair.exists_measure_ball_ge_of_isHCenter` at `x_∞` and radius `ρ/4`). The time
`Δ` is any number in `(0, forwardMassTime H ρb ρ m]` with `t(x_∞) + Δ < hi`; for UC-B's
realization `t(x_∞) + δ_w ≤ hi` with the window margin `δ_w = windowMargin s₀ t(x_∞) s' (r²/3)`.
No Gaussian profile enters: only Chebyshev's inequality for the variance bound
`Var(δ_{z*}, ν_{z;w₀}) ≤ H (w₁ - w₀)` of an `H`-centre.

## Labels

**P**: a new proof of the time extent of Claim 9.23.2 from the realization data, UC6 and the mass
input of `X^∞`. No new hypothesis, no `α`. No K. The two `_of_stageMass` forms are **P** given
their stage mass hypothesis.
-/

open Set Filter MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

namespace Lemma923Map

/-! ### The forward time and the mass radius -/

/-- **The forward time of UC3**
`min (c' ρb²/2) (min (m ρ²/(4 (H + 1))) (ρb²/(8 (C' + 1)²)))`, where `(c', C') = centreConsts H`
are the constants of Proposition 9.16(b) in chart form, `ρb` is the stage radius of UC6, `ρ` the
radius and `m` the mass of S4X. It bounds the time step `Δ` of the forward-mass argument; see
`forwardMassTime_spec`. -/
def forwardMassTime (H : ℝ≥0) (ρb ρ m : ℝ) : ℝ :=
  min ((centreConsts.{u} H).1 * ρb ^ 2 / 2)
    (min (m * ρ ^ 2 / (4 * ((H : ℝ) + 1))) (ρb ^ 2 / (8 * ((centreConsts.{u} H).2 + 1) ^ 2)))

/-- The forward time is positive. -/
theorem forwardMassTime_pos {ρb ρ m : ℝ} (hρb : 0 < ρb) (hρ : 0 < ρ) (hm : 0 < m) :
    0 < forwardMassTime.{u} H ρb ρ m := by
  obtain ⟨hc', hC'⟩ := centreConsts_pos.{u} H
  unfold forwardMassTime
  positivity

/-- **The three constraints of the forward step.** If `Δ ≤ forwardMassTime H ρb ρ m` and the time
gap `Δ'` is at most `2Δ`, then `Δ' ≤ c' ρb²` (the time condition of Proposition 9.16(b)),
`H Δ' ≤ (m/2) ρ²` (Chebyshev at an `H`-centre with radius `ρ` and mass `m/2`) and
`C' √Δ' < ρb/2` (the displacement of Proposition 9.16(b)), `(c', C') = centreConsts H`. -/
theorem forwardMassTime_spec {ρb ρ m Δ Δ' : ℝ} (hρb : 0 < ρb) (hΔ' : 0 ≤ Δ')
    (h2 : Δ' ≤ 2 * Δ) (hΔ : Δ ≤ forwardMassTime.{u} H ρb ρ m) :
    Δ' ≤ (centreConsts.{u} H).1 * ρb ^ 2 ∧ (H : ℝ) * Δ' ≤ m / 2 * ρ ^ 2 ∧
      (centreConsts.{u} H).2 * Real.sqrt Δ' < ρb / 2 := by
  obtain ⟨hc', hC'⟩ := centreConsts_pos.{u} H
  set c' := (centreConsts.{u} H).1
  set C' := (centreConsts.{u} H).2
  have h₁ : Δ ≤ c' * ρb ^ 2 / 2 := hΔ.trans (min_le_left _ _)
  have h₂ : Δ ≤ m * ρ ^ 2 / (4 * ((H : ℝ) + 1)) :=
    hΔ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : Δ ≤ ρb ^ 2 / (8 * (C' + 1) ^ 2) :=
    hΔ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hH : (0 : ℝ) ≤ H := H.2
  refine ⟨by linarith, ?_, ?_⟩
  · have h₂' : 4 * ((H : ℝ) + 1) * Δ ≤ m * ρ ^ 2 := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at h₂
    nlinarith
  · have h₃' : 8 * (C' + 1) ^ 2 * Δ ≤ ρb ^ 2 := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at h₃
    have hsq : (C' + 1) * Real.sqrt Δ' ≤ ρb / 2 := by
      rw [show (C' + 1) * Real.sqrt Δ' = Real.sqrt ((C' + 1) ^ 2 * Δ') by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    rcases (Real.sqrt_nonneg Δ').eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      positivity
    · nlinarith

/-- **The radius of the mass bound S4X for UC3** `uniformStageBallRadius n r / (4 L)`,
`L = distortion n`: with it, twice the distorted Chebyshev radius stays inside the stage ball of
UC6. It depends only on the dimension `n` and the chart scale `r`. -/
def forwardMassRadius (n : ℕ) (r : ℝ) : ℝ :=
  ChartFlow.uniformStageBallRadius n r / (4 * distortion n)

/-- The radius of the mass bound is positive. -/
theorem forwardMassRadius_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < forwardMassRadius n r :=
  div_pos (ChartFlow.uniformStageBallRadius_pos hr) (by linarith [one_le_distortion n])

/-- The stage radius of UC6 is at most the uniform room. -/
private theorem uniformStageBallRadius_le_room (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ChartFlow.uniformStageBallRadius n r ≤ ChartFlow.uniformRoomRadius n r := by
  have hΛ := ChartFlow.one_le_distortionFactor n
  have hcap := ChartFlow.captureRadius_pos n hr
    (by have := terminalRadius_pos n hr; positivity : 0 < terminalRadius n r / 8)
  have hsp := ChartFlow.uniformSpaceRadius_pos (n := n) hr
  have hs : 1 ≤ 4 * Real.sqrt (distortion n) := by linarith [one_le_sqrt_distortion n]
  have h1 : ChartFlow.uniformStageBallRadius n r ≤ ChartFlow.uniformSpaceRadius n r :=
    div_le_self hsp.le hs
  have h2 : ChartFlow.uniformSpaceRadius n r ≤
      ChartFlow.captureRadius n r (terminalRadius n r / 8) /
        (16 * ChartFlow.distortionFactor n) := min_le_left _ _
  have h3 : ChartFlow.captureRadius n r (terminalRadius n r / 8) /
      (16 * ChartFlow.distortionFactor n) ≤
      ChartFlow.captureRadius n r (terminalRadius n r / 8) / 6 :=
    div_le_div_of_nonneg_left hcap.le (by norm_num) (by linarith)
  exact le_min (by linarith [ChartFlow.uniformSpaceRadius_le n r]) (by linarith)

namespace Realization

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- The flows `X^{idx k}` of a realization satisfy the hypotheses of Proposition 9.16 (the
private `flow_facts` of `Lemma923MapKernel`, restated). -/
private theorem forward_flow_facts (D : Realization P C J H L τ xInf xs) (k : ℕ) :
    (P (some (D.idx k))).times.OrdConnected ∧
      (∀ b ∈ (P (some (D.idx k))).times, ∃ a ∈ (P (some (D.idx k))).times, a < b) ∧
      (P (some (D.idx k))).flow.IsHConcentrated H ∧
      (P (some (D.idx k))).flow.IsAlmostAlwaysIntrinsic := by
  obtain ⟨w₀, hw₀⟩ := D.exists_isGoodTime
  have hS := D.timewise w₀ ⟨(P none).subset (D.times_none hw₀.1), hw₀.2.1⟩ id strictMono_id
  have heq : (P (some (D.idx k))).times = I (some (D.idx k)) :=
    (P _).subset.antisymm (hS.fullyDefined (some k))
  refine ⟨hS.ordConnected_times (some k), fun b hb => ?_, hS.hConcentrated (some k),
    hS.almostAlwaysIntrinsic k⟩
  rw [heq] at hb ⊢
  exact hS.leftOpen (some k) b hb

/-- **Steps 2–4 of the forward-mass argument at one stage** (UC3). Let `w₀ ≤ w₁` be times of the
window, `w₀` intrinsic for `X^{idx k}`, and let the stage `k` satisfy: points within `ρb` of the
centre `c` for the pulled-back metric at a window time lie in `M'` (`hspace`, UC6), and
`d_{g_k(w₁)}(c, ·) ≤ Λ d_{g_k(w₀)}(c, ·)` (`hdist`, the stage distortion). Let
`4 Λ ρ ≤ ρb ≤ ρ₀`, `Λ ≥ 1`, `H (w₁ - w₀) ≤ (m/2) ρ²`, `w₁ - w₀ ≤ c' ρ₀²` and
`C' √(w₁ - w₀) < ρb/2`, `(c', C') = centreConsts H`. If the conjugate heat kernel of
`z ∈ X^{idx k}_{w₁}` gives the ball `B(x_k(w₀), ρ)` mass `> m/2` at `w₀`, then `z = φ_{k,w₁}(q)`
with `q ∈ closure M'` in the connected component of the centre.

Chebyshev at an `H`-centre `z*` of `z` (`MetricFlow.kernel_compl_ball_le_of_isHCenter`) puts `z*`
within `2ρ` of `x_k(w₀)`; `ball_slice_subset_image` gives `z* = φ_{k,w₀}(q*)` with `q* ∈ M'`;
Proposition 9.16(b) in chart form (`centreConsts_spec`) at the chart point of `q*`, with the room
and the curvature bound at `q*`, gives `q` with `d_{g_k(w₁)}(q*, q) ≤ C' √(w₁ - w₀)`. -/
theorem mem_image_slice_of_ofReal_lt_kernel (D : Realization P C J H L τ xInf xs) (k : ℕ)
    {w₀ w₁ : ℝ} (hw₀ : w₀ ∈ Ioo D.lo D.hi) (hw₁ : w₁ ∈ Ioo D.lo D.hi) (h₀₁ : w₀ ≤ w₁)
    (hint : (P (some (D.idx k))).flow.IsIntrinsicAt ⟨w₀, D.times_some k hw₀⟩)
    {ρ ρb Λ m : ℝ} (hρ : 0 < ρ) (hΛ : 1 ≤ Λ) (hρΛ : 4 * Λ * ρ ≤ ρb) (hρb : ρb ≤ D.ρ₀)
    (hspace : ∀ w ∈ Ioo D.lo D.hi, ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q <
        ENNReal.ofReal ρb → q ∈ D.space)
    (hdist : ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w₁ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q ≤
        ENNReal.ofReal Λ *
          riemannianEDistOf (L.pullback k (w₀ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q)
    (hcheb : (H : ℝ) * (w₁ - w₀) ≤ m / 2 * ρ ^ 2)
    (hc' : w₁ - w₀ ≤ (centreConsts.{u} H).1 * D.ρ₀ ^ 2)
    (hC' : (centreConsts.{u} H).2 * Real.sqrt (w₁ - w₀) < ρb / 2)
    (z : (P (some (D.idx k))).flow.Slice ⟨w₁, D.times_some k hw₁⟩)
    (hz : ENNReal.ofReal (m / 2) < (P (some (D.idx k))).flow.kernel ⟨w₀, D.times_some k hw₀⟩
      ⟨w₁, D.times_some k hw₁⟩ h₀₁ z (ball (D.slice k hw₀ ⟨L.center, L.center_mem⟩) ρ)) :
    z ∈ D.slice k hw₁ '' (closure D.space ∩
      connectedComponent (⟨L.center, L.center_mem⟩ : L.domain)) := by
  set c : L.domain := ⟨L.center, L.center_mem⟩ with hc
  obtain ⟨hord, hleft, hH, hai⟩ := D.forward_flow_facts k
  have hC'0 := (centreConsts_pos.{u} H).2
  have hρb0 : 0 < ρb := by nlinarith
  have h2ρ : 2 * ρ ≤ ρb := by nlinarith
  -- step 2: an `H`-centre `z*` of `z` at `w₀`; by Chebyshev, `B(x_k(w₀), ρ)` meets `B(z*, ρ)`
  obtain ⟨zs, hzs⟩ := (P (some (D.idx k))).flow.exists_isHCenter hH ⟨w₀, D.times_some k hw₀⟩
    ⟨w₁, D.times_some k hw₁⟩ h₀₁ z
  have hcomp : (P (some (D.idx k))).flow.kernel ⟨w₀, D.times_some k hw₀⟩
      ⟨w₁, D.times_some k hw₁⟩ h₀₁ z (ball zs ρ)ᶜ ≤ ENNReal.ofReal (m / 2) := by
    refine (kernel_compl_ball_le_of_isHCenter _ _ _ h₀₁ hzs hρ).trans ?_
    rw [← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity)]
    exact hcheb
  obtain ⟨a, ha₁, ha₂⟩ : ∃ a ∈ ball (D.slice k hw₀ c) ρ, a ∈ ball zs ρ := by
    by_contra hne
    push Not at hne
    exact (hz.trans_le ((measure_mono fun a ha => hne a ha).trans hcomp)).false
  have hzs2 : zs ∈ ball (D.slice k hw₀ c) (2 * ρ) := by
    rw [mem_ball] at ha₁ ha₂ ⊢
    calc dist zs (D.slice k hw₀ c) ≤ dist zs a + dist a (D.slice k hw₀ c) := dist_triangle _ _ _
      _ < ρ + ρ := add_lt_add (by rwa [dist_comm]) ha₁
      _ = 2 * ρ := by ring
  -- step 3: `z* = φ_{k,w₀}(q*)` with `d(c, q*) < 2ρ` at `w₀`, so `q* ∈ M'`
  obtain ⟨qs, hqs, rfl⟩ := D.ball_slice_subset_image k hw₀ hint
    (subset_closure D.center_mem_space) (h2ρ.trans hρb) hzs2
  have hqs' : riemannianEDistOf (L.pullback k (w₀ - τ (L.sub k))) c qs <
      ENNReal.ofReal (2 * ρ) := hqs
  have hqscl : qs ∈ closure D.space :=
    subset_closure (hspace w₀ hw₀ qs (hqs'.trans_le (ENNReal.ofReal_le_ofReal h2ρ)))
  -- step 4: Proposition 9.16(b) at the chart point of `q*`, lifted by the room at `q*`
  have h₁ : w₀ ∈ (D.chart k).times := (D.window_openTimes k (Ioo_subset_Icc_self hw₀)).1
  have h₂ : w₁ ∈ (D.chart k).times := (D.window_openTimes k (Ioo_subset_Icc_self hw₁)).1
  obtain ⟨hcpt, hlift⟩ := D.room k w₁ hw₁ qs hqscl
  obtain ⟨b, hb, hb99, hbC, -⟩ := centreConsts_spec.{u} H (P (some (D.idx k))).flow hord hleft hH
    hai (D.chart k) (D.toCarrier k qs) ⟨w₀, D.times_some k hw₀⟩ ⟨w₁, D.times_some k hw₁⟩ h₁ h₂
    h₀₁ (D.window_openTimes k (Ioo_subset_Icc_self hw₀)) D.ρ₀_pos hc' hcpt
    (D.curvature k qs hqscl w₀ hw₀ w₁ hw₁ h₀₁) z hzs
  obtain ⟨q, hqb, hdq⟩ := hlift b
    (hb99.trans_le (ENNReal.ofReal_le_ofReal (by linarith [D.ρ₀_pos])))
  have hzq : D.slice k hw₁ q = z := by
    change (D.chart k).slice ⟨w₁, h₂⟩ (D.toCarrier k q) = z
    rw [hqb]
    exact hb
  -- `q` is within `ρb` of the centre at `w₁` (stage distortion), so `q ∈ M'`, and `q` lies in
  -- the connected component of the centre
  have hdq' : riemannianEDistOf (L.pullback k (w₁ - τ (L.sub k))) c q < ENNReal.ofReal ρb := by
    calc riemannianEDistOf (L.pullback k (w₁ - τ (L.sub k))) c q
        ≤ riemannianEDistOf (L.pullback k (w₁ - τ (L.sub k))) c qs +
          riemannianEDistOf (L.pullback k (w₁ - τ (L.sub k))) qs q :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal Λ * ENNReal.ofReal (2 * ρ) +
          ENNReal.ofReal ((centreConsts.{u} H).2 * Real.sqrt (w₁ - w₀)) := by
          refine add_le_add ((hdist qs).trans (by gcongr)) ?_
          rw [hdq]
          exact hbC
      _ = ENNReal.ofReal (Λ * (2 * ρ) + (centreConsts.{u} H).2 * Real.sqrt (w₁ - w₀)) := by
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by nlinarith)
            (by positivity)]
      _ < ENNReal.ofReal ρb := (ENNReal.ofReal_lt_ofReal_iff hρb0).2 (by nlinarith)
  refine ⟨q, ⟨subset_closure (hspace w₁ hw₁ q hdq'), ?_⟩, hzq⟩
  have hcball : c ∈ riemannianBallOf (L.pullback k (w₁ - τ (L.sub k))) c ρb := by
    change riemannianEDistOf _ c c < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρb0
  exact (isPathConnected_riemannianBallOf _ c hρb0).isConnected.isPreconnected
    |>.subset_connectedComponent hcball hdq'

section Mass

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **Steps 1–4 of the forward-mass argument at one stage: the forward mass** (UC3). Under the
hypotheses of `mem_image_slice_of_ofReal_lt_kernel`, let the slice map at `w₁` be a measurable
embedding and let `μ^{idx k}_{w₀}(B(x_k(w₀), ρ)) ≥ m > 0` (S4X). Then
`μ^{idx k}_{w₁}(φ_{k,w₁}(closure M' ∩ C(c))) ≥ m/2`, `C(c)` the connected component of the centre:
by the reproduction formula `μ_{w₀}(B) = ∫ ν_{z;w₀}(B) dμ_{w₁}(z)`
(`ConjugateHeatFlow.reproduction`), and `ν_{z;w₀}(B) > m/2` only on that image. -/
theorem ofReal_half_le_measure_image_slice (D : Realization P C J H L τ xInf xs) (k : ℕ)
    {w₀ w₁ : ℝ} (hw₀ : w₀ ∈ Ioo D.lo D.hi) (hw₁ : w₁ ∈ Ioo D.lo D.hi) (h₀₁ : w₀ ≤ w₁)
    (hint : (P (some (D.idx k))).flow.IsIntrinsicAt ⟨w₀, D.times_some k hw₀⟩)
    {ρ ρb Λ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hΛ : 1 ≤ Λ) (hρΛ : 4 * Λ * ρ ≤ ρb)
    (hρb : ρb ≤ D.ρ₀)
    (hspace : ∀ w ∈ Ioo D.lo D.hi, ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q <
        ENNReal.ofReal ρb → q ∈ D.space)
    (hdist : ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w₁ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q ≤
        ENNReal.ofReal Λ *
          riemannianEDistOf (L.pullback k (w₀ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q)
    (hcheb : (H : ℝ) * (w₁ - w₀) ≤ m / 2 * ρ ^ 2)
    (hc' : w₁ - w₀ ≤ (centreConsts.{u} H).1 * D.ρ₀ ^ 2)
    (hC' : (centreConsts.{u} H).2 * Real.sqrt (w₁ - w₀) < ρb / 2)
    (hemb : MeasurableEmbedding (D.slice k hw₁))
    (hmass : ENNReal.ofReal m ≤ ((P (some (D.idx k))).conjugate.probability
      ⟨w₀, D.times_some k hw₀⟩ : Measure _) (ball (D.slice k hw₀ ⟨L.center, L.center_mem⟩) ρ)) :
    ENNReal.ofReal (m / 2) ≤ ((P (some (D.idx k))).conjugate.probability
      ⟨w₁, D.times_some k hw₁⟩ : Measure _) (D.slice k hw₁ '' (closure D.space ∩
        connectedComponent (⟨L.center, L.center_mem⟩ : L.domain))) := by
  have : BorelSpace L.domain := borelSpace_borelOf L.domain
  set S := D.slice k hw₁ '' (closure D.space ∩
    connectedComponent (⟨L.center, L.center_mem⟩ : L.domain)) with hSdef
  have hSm : MeasurableSet S :=
    hemb.measurableSet_image.2 (isClosed_closure.inter isClosed_connectedComponent).measurableSet
  set B := ball (D.slice k hw₀ ⟨L.center, L.center_mem⟩) ρ with hBdef
  set κ := (P (some (D.idx k))).flow.kernel ⟨w₀, D.times_some k hw₀⟩ ⟨w₁, D.times_some k hw₁⟩
    h₀₁ with hκdef
  set μ₁ := ((P (some (D.idx k))).conjugate.probability ⟨w₁, D.times_some k hw₁⟩ :
    Measure ((P (some (D.idx k))).flow.Slice ⟨w₁, D.times_some k hw₁⟩)) with hμ₁def
  -- step 1: the reproduction formula `μ_{w₀}(B) = ∫ ν_{z;w₀}(B) dμ_{w₁}(z)`
  have hrep : ((P (some (D.idx k))).conjugate.probability ⟨w₀, D.times_some k hw₀⟩ :
      Measure _) B = ∫⁻ z, κ z B ∂μ₁ := by
    rw [(P (some (D.idx k))).conjugate.reproduction ⟨w₀, D.times_some k hw₀⟩
        ⟨w₁, D.times_some k hw₁⟩ h₀₁,
      Measure.bind_apply measurableSet_ball (ProbabilityTheory.Kernel.measurable _).aemeasurable]
  -- steps 2–4: `ν_{z;w₀}(B) > m/2` only on the image of the compact set
  have hpt : ∀ z, κ z B ≤ S.indicator 1 z + ENNReal.ofReal (m / 2) := by
    intro z
    by_cases hz : ENNReal.ofReal (m / 2) < κ z B
    · rw [indicator_of_mem (D.mem_image_slice_of_ofReal_lt_kernel k hw₀ hw₁ h₀₁ hint hρ hΛ hρΛ
        hρb hspace hdist hcheb hc' hC' z hz), Pi.one_apply]
      exact le_add_right prob_le_one
    · exact le_add_left (not_lt.1 hz)
  have hint' : ∫⁻ z, κ z B ∂μ₁ ≤ μ₁ S + ENNReal.ofReal (m / 2) := by
    calc ∫⁻ z, κ z B ∂μ₁ ≤ ∫⁻ z, (S.indicator 1 z + ENNReal.ofReal (m / 2)) ∂μ₁ :=
          lintegral_mono hpt
      _ = μ₁ S + ENNReal.ofReal (m / 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hSm, lintegral_const,
            measure_univ, mul_one]
  have h2 : ENNReal.ofReal (m / 2) + ENNReal.ofReal (m / 2) ≤ μ₁ S + ENNReal.ofReal (m / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact hmass.trans (hrep.le.trans hint')
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2

/-- **UC3 for a realization with the stage controls of UC6** (the engine of
`exists_pos_density_limit_forward`). Let the slice maps be measurable embeddings pulling the
conjugate heat measures back to the densities `u` (`hemb`, `hν`), and let `v` be a continuous,
locally uniform limit of the pulled-back densities along `φ` (IC-45's output). Let, for all large
`k`, the points within `ρb` of the centre at a window time lie in `M'` (`hspace`) and the
pulled-back distances from the centre at two window times compare with the factor `Λ ≥ 1`
(`hdist`); let `4 Λ ρ ≤ ρb ≤ ρ₀`, and let S4X hold with radius `ρ` and mass `m > 0` (`hS4`).
Then for every `Δ ∈ (0, forwardMassTime H ρb ρ m]` with `t(x_∞) + Δ < hi`, `v(Δ, q) > 0` for some
`q ∈ closure M'` in the connected component of the centre. -/
theorem exists_pos_density_limit_forward_of_stage (D : Realization P C J H L τ xInf xs)
    (u : ∀ i, ℝ → M i → ℝ)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {ρ ρb Λ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hΛ : 1 ≤ Λ) (hρΛ : 4 * Λ * ρ ≤ ρb)
    (hρb : ρb ≤ D.ρ₀)
    (hspace : ∀ᶠ k in atTop, ∀ w ∈ Ioo D.lo D.hi, ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q <
        ENNReal.ofReal ρb → q ∈ D.space)
    (hdist : ∀ᶠ k in atTop, ∀ w₀ ∈ Ioo D.lo D.hi, ∀ w₁ ∈ Ioo D.lo D.hi, ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w₁ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q ≤
        ENNReal.ofReal Λ *
          riemannianEDistOf (L.pullback k (w₀ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q)
    (hS4 : ∃ δ : ℝ, 0 < δ ∧ ∀ w (hg : D.IsGoodTime w), w < (xInf.time : ℝ) →
      (xInf.time : ℝ) - w < δ → ∀ᶠ k in atTop,
        ENNReal.ofReal m ≤ ((P (some (D.idx k))).conjugate.probability
          ⟨w, D.times_some k hg.1⟩ : Measure _)
          (ball (D.slice k hg.1 ⟨L.center, L.center_mem⟩) ρ))
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔf : Δ ≤ forwardMassTime.{u} H ρb ρ m)
    (hΔw : (xInf.time : ℝ) + Δ < D.hi) :
    ∃ q ∈ closure D.space ∩ connectedComponent (⟨L.center, L.center_mem⟩ : L.domain),
      0 < v (Δ, q.val) := by
  by_contra hneg
  push Not at hneg
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have : BorelSpace L.domain := borelSpace_borelOf L.domain
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit Δ)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  set c : L.domain := ⟨L.center, L.center_mem⟩ with hc
  set K : Set L.domain := closure D.space ∩ connectedComponent c with hKdef
  have hKc : IsCompact K := D.isCompact_closure_space.inter_right isClosed_connectedComponent
  have hKm : MeasurableSet K := (isClosed_closure.inter isClosed_connectedComponent).measurableSet
  have hρb0 : 0 < ρb := by nlinarith
  -- the forward time `w₁ = t(x_∞) + Δ`, at the stage `Δ` of the limit
  set T : ℝ := (xInf.time : ℝ) with hT
  have hw₁ : T + Δ ∈ Ioo D.lo D.hi := ⟨by linarith [D.time_mem.1], hΔw⟩
  have hσ₁ : Δ ∈ Ioo ((s + t) / 2) t := by
    have h := D.sub_time_mem_Ioo hw₁
    rwa [add_sub_cancel_left] at h
  -- the volume budget `V` and a density level `ε` with `ε V < m/2`
  set V : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 ^ Module.finrank ℝ E)) *
    riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit Δ) K
  have hV : V ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc.measure_lt_top.ne
  obtain ⟨ε, hε, hεV⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε * V < ENNReal.ofReal (m / 2) := by
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * V) (𝓝[>] 0) (𝓝 0) := by
      have h := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
        (Or.inr hV)
      rw [ENNReal.ofReal_zero, zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h₁, h₂⟩ := ((hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2
      (half_pos hm)))).and self_mem_nhdsWithin).exists
    exact ⟨ε, h₂, h₁⟩
  -- the two uniform events as `(σ, n) → (Δ, ∞)`, read at the indices `φ n`
  have hφ' : Tendsto (fun p : ℝ × ℕ => (p.1, φ p.2)) (𝓝 Δ ×ˢ atTop) (𝓝 Δ ×ˢ atTop) :=
    tendsto_fst.prodMk (hφ.tendsto_atTop.comp tendsto_snd)
  have hev : ∀ᶠ p : ℝ × ℕ in 𝓝 Δ ×ˢ atTop,
      (∀ x ∈ K, ∀ X : TangentSpace 𝓘(ℝ, E) x,
        (L.pullback (φ p.2) p.1).inner x X X ≤ 2 * (L.limit Δ).inner x X X) ∧
      ∀ x ∈ K, dist (L.pullbackFun u (φ p.2) (p.1, x.val)) (v (Δ, x.val)) < ε := by
    filter_upwards [hφ'.eventually (L.eventually_quadratic_bounds_pullback hσ₁ hKc one_pos),
      L.eventually_dist_pullbackFun_lt u hvc hvu hσ₁ hKc hε] with p h₂ h₃
    refine ⟨fun x hx X => ?_, h₃⟩
    have h := (h₂ x hx X).2
    rwa [one_add_one_eq_two] at h
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 hev
  obtain ⟨δ₀, hδ₀, hδ₀pa⟩ := Metric.eventually_nhds_iff.1 hpa
  -- S4X and one good time `w₀ ∈ (t(x_∞) - min δ₄ Δ, t(x_∞))`
  obtain ⟨δ₄, hδ₄, hS4'⟩ := hS4
  obtain ⟨Q, -, hQ, hdense⟩ := D.exists_countable_dense_isGoodTime
  have hlo := D.time_mem.1
  have hhi := D.time_mem.2
  have hmin : 0 < min δ₄ Δ := lt_min hδ₄ hΔ
  have ha₁ := le_max_left D.lo (T - min δ₄ Δ)
  have ha₂ := le_max_right D.lo (T - min δ₄ Δ)
  have haT : max D.lo (T - min δ₄ Δ) < T := max_lt hlo (by linarith)
  obtain ⟨w₀, hwa, hwQ⟩ := mem_closure_iff.1
    (hdense (show (max D.lo (T - min δ₄ Δ) + T) / 2 ∈ Ioo D.lo D.hi from
      ⟨by linarith, by linarith⟩)) (Ioo (max D.lo (T - min δ₄ Δ)) T) isOpen_Ioo
    ⟨by linarith, by linarith⟩
  have hg := hQ w₀ hwQ
  have hw₀ := hg.1
  have hw₀T : w₀ < T := hwa.2
  have hTw₄ : T - w₀ < δ₄ := by linarith [hwa.1, min_le_left δ₄ Δ]
  have hTwΔ : T - w₀ < Δ := by linarith [hwa.1, min_le_right δ₄ Δ]
  have h₀₁ : w₀ ≤ T + Δ := by linarith
  -- the constraints of the forward step, from `w₁ - w₀ ≤ 2Δ`
  obtain ⟨hc', hcheb, hC'⟩ := forwardMassTime_spec.{u} (H := H) hρb0
    (show (0 : ℝ) ≤ T + Δ - w₀ by linarith) (show T + Δ - w₀ ≤ 2 * Δ by linarith) hΔf
  have hc'' : T + Δ - w₀ ≤ (centreConsts.{u} H).1 * D.ρ₀ ^ 2 :=
    hc'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρb0.le hρb 2)
      (centreConsts_pos.{u} H).1.le)
  -- a large index `k = φ n`: S4X, UC6 and the distortion hold, and the stage is near `Δ`
  have hstage : ∀ᶠ n in atTop, dist (T + Δ - τ (L.sub (φ n))) Δ < δ₀ := by
    have h : Tendsto (fun n => T + Δ - τ (L.sub (φ n))) atTop (𝓝 (T + Δ - T)) :=
      tendsto_const_nhds.sub (D.tendsto_base_time.comp hφ.tendsto_atTop)
    rw [add_sub_cancel_left] at h
    exact Metric.tendsto_nhds.1 h δ₀ hδ₀
  obtain ⟨n, hn4, hnsp, hndist, hn0, hnb⟩ :=
    ((hφ.tendsto_atTop.eventually (hS4' w₀ hg hw₀T hTw₄)).and
      ((hφ.tendsto_atTop.eventually hspace).and ((hφ.tendsto_atTop.eventually hdist).and
        (hstage.and hpb)))).exists
  obtain ⟨hquad, hdens⟩ := hpab (hδ₀pa hn0) hnb
  -- steps 1–4 at the stage `φ n`
  have hmass := D.ofReal_half_le_measure_image_slice (φ n) hw₀ hw₁ h₀₁ (hg.2.2.2.2 (φ n)) hρ hm
    hΛ hρΛ hρb hnsp (hndist w₀ hw₀ (T + Δ) hw₁) hcheb hc'' hC' (hemb (φ n) (T + Δ) hw₁) hn4
  -- the volume of `K` for the pulled-back metric is at most `V`
  have hvolK : riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
      (L.pullback (φ n) (T + Δ - τ (L.sub (φ n)))) K ≤ V := by
    have h := Measure.le_iff'.1 (volumeMeasure_restrict_le (L.limit Δ)
      (L.pullback (φ n) (T + Δ - τ (L.sub (φ n)))) two_pos hKm hquad) univ
    rwa [Measure.restrict_apply_univ, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul] at h
  -- step 5: the chain `m/2 ≤ μ(φ_{k,w₁}(K)) = ∫_K u dvol ≤ ε vol(K) ≤ ε V < m/2`
  have hle : ENNReal.ofReal (m / 2) ≤ ENNReal.ofReal ε * V := by
    calc ENNReal.ofReal (m / 2)
        ≤ ((P (some (D.idx (φ n)))).conjugate.probability ⟨T + Δ, D.times_some (φ n) hw₁⟩ :
          Measure _) (D.slice (φ n) hw₁ '' K) := hmass
      _ = (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
            (L.pullback (φ n) (T + Δ - τ (L.sub (φ n))))).withDensity
          (fun q => ENNReal.ofReal (L.pullbackFun u (φ n) (T + Δ - τ (L.sub (φ n)), q.val)))
            K := by
          rw [← hν (φ n) (T + Δ) hw₁, (hemb (φ n) (T + Δ) hw₁).comap_apply]
      _ = ∫⁻ q in K, ENNReal.ofReal (L.pullbackFun u (φ n) (T + Δ - τ (L.sub (φ n)), q.val))
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
            (L.pullback (φ n) (T + Δ - τ (L.sub (φ n)))) :=
          withDensity_apply _ hKm
      _ ≤ ∫⁻ _ in K, ENNReal.ofReal ε
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
            (L.pullback (φ n) (T + Δ - τ (L.sub (φ n)))) := by
          refine setLIntegral_mono measurable_const fun q hq => ENNReal.ofReal_le_ofReal ?_
          have h := hdens q hq
          rw [Real.dist_eq, abs_lt] at h
          linarith [hneg q hq, h.2]
      _ = ENNReal.ofReal ε * riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
            (L.pullback (φ n) (T + Δ - τ (L.sub (φ n)))) K := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ε * V := by gcongr
  exact lt_irrefl _ (hle.trans_lt hεV)

end Mass

end Generic

section Chart

open ChartFlow

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

variable {n : ℕ} {c : ℕ → ChartFlow.{w} n} {r α r₁ R₁ : ℝ} {hr : 0 < r}
  {L : ChartFlowLimit c hr r₁ R₁} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **UC6 for UC3**: the stage form of UC6 at the radius `uniformStageBallRadius n r`
(`Realization.eventually_mem_space_of_pullback_lt`) and the stage distortion with the factor
`L = distortion n` between two window times (`ChartFlowLimit.inner_pullback_le` twice, through
the base time `0`), for a realization of a local flow limit of chart flows whose `M'` contains the
limit ball of radius `uniformSpaceRadius n r` at the base time. -/
private theorem forward_stage_controls (D : Realization P C J H L τ xInf xs)
    (hb : ∀ i, (c i).Bounds r α)
    (hK : IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (r / 4)))
    (hsp : riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (uniformSpaceRadius n r) ⊆ D.space) :
    (∀ᶠ k in atTop, ∀ w ∈ Ioo D.lo D.hi, ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q <
        ENNReal.ofReal (uniformStageBallRadius n r) → q ∈ D.space) ∧
    ∀ᶠ k in atTop, ∀ w₀ ∈ Ioo D.lo D.hi, ∀ w₁ ∈ Ioo D.lo D.hi, ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w₁ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q ≤
        ENNReal.ofReal (distortion n) *
          riemannianEDistOf (L.pullback k (w₀ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q := by
  refine ⟨D.eventually_mem_space_of_pullback_lt hb (uniformSpaceRadius_pos hr)
    (by linarith [uniformSpaceRadius_le n r]) hK hsp,
    Eventually.of_forall fun k w₀ hw₀ w₁ hw₁ q => ?_⟩
  have hL : 0 ≤ distortion n := by linarith [one_le_distortion n]
  have h₁ : riemannianEDistOf (L.pullback k (w₁ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q ≤
      ENNReal.ofReal (Real.sqrt (distortion n)) *
        riemannianEDistOf (L.pullback k 0) ⟨L.center, L.center_mem⟩ q :=
    edistOf_le_of_quad _ _ (by linarith [one_le_distortion n])
      (fun x X => (ChartFlowLimit.inner_pullback_le hb L k
        (Ioo_subset_Icc_self (D.window k w₁ hw₁)) x X).1) _ _
  have h₀ := ChartFlowLimit.riemannianEDistOf_pullback_zero_le hb L k
    (Ioo_subset_Icc_self (D.window k w₀ hw₀)) ⟨L.center, L.center_mem⟩ q
  calc riemannianEDistOf (L.pullback k (w₁ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q
      ≤ ENNReal.ofReal (Real.sqrt (distortion n)) *
        (ENNReal.ofReal (Real.sqrt (distortion n)) *
          riemannianEDistOf (L.pullback k (w₀ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q) :=
        h₁.trans (by gcongr)
    _ = ENNReal.ofReal (distortion n) *
          riemannianEDistOf (L.pullback k (w₀ - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hL]

/-- **UC3: the forward-mass step** (the quantitative replacement for the time shrink of CP-M.4;
Bamler, Claim 9.23.2, the time extent `t'' > t(x_∞)`). Let `D` be a realization of a local flow
limit `L` of chart flows with the bounds of Definition 9.20 at `(r, α)`, with the shape of UC-B's
realization (`exists_chartRealization_of_chartFlows_uniformShape`): the closed limit ball of
radius `r/4` about the centre at the base time is compact, `M'` contains the limit ball of radius
`uniformSpaceRadius n r`, and `ρ₀ ≥ uniformRoomRadius n r`. Let the slice maps pull the conjugate
heat measures back to the densities `u` (`hemb`, `hν`, CP-M-b) and let `v` be IC-45's density limit
along `φ`. Let `X^∞` give the mass `m₃` to the balls of radius `ρ/4` about the `H`-centres of
`x_∞` at the times `s'` with `t(x_∞) - s' < δ₃` (`hS3`, from
`MetricFlowPair.exists_measure_ball_ge_of_isHCenter`), with `0 < ρ ≤ forwardMassRadius n r` and
`0 < m`, `ofReal m < m₃`.

Then for EVERY `Δ` with `0 < Δ ≤ forwardMassTime H (uniformStageBallRadius n r) ρ m` and
`t(x_∞) + Δ < hi`, `v(Δ, q) > 0` at some point `q` of the compact set `closure M' ∩ C(c)`, `C(c)`
the connected component of the centre. The bound on `Δ` is a named function of `H`, `n`, `r`, `ρ`
and `m` only; it does not depend on the subsequence of the realization. -/
theorem exists_pos_density_limit_forward (D : Realization P C J H L τ xInf xs)
    (hb : ∀ i, (c i).Bounds r α)
    (hK : IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (r / 4)))
    (hsp : riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (uniformSpaceRadius n r) ⊆ D.space)
    (hρ₀ : uniformRoomRadius n r ≤ D.ρ₀)
    (u : ∀ i, ℝ → baseBall (c i).metric (c i).time (c i).point r → ℝ)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
          (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v
      (Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q) →
      IsCompact K → TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ forwardMassRadius n r)
    {m₃ : ℝ≥0∞} {δ₃ : ℝ} (hδ₃ : 0 < δ₃)
    (hS3 : ∀ (s' : (P none).times) (hsT : s' ≤ xInf.time), (xInf.time : ℝ) - s' < δ₃ →
      ∀ z : (P none).flow.Slice s', (P none).flow.IsHCenter H s' xInf.time hsT xInf.point z →
        m₃ ≤ ((P none).conjugate.probability s' : Measure _) (ball z (ρ / 4)))
    {m : ℝ} (hm : 0 < m) (hmm₃ : ENNReal.ofReal m < m₃)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔf : Δ ≤ forwardMassTime.{u} H (uniformStageBallRadius n r) ρ m)
    (hΔw : (xInf.time : ℝ) + Δ < D.hi) :
    ∃ q ∈ closure D.space ∩ connectedComponent (⟨L.center, L.center_mem⟩ : L.domain),
      0 < v (Δ, q.val) := by
  obtain ⟨hspace, hdist⟩ := D.forward_stage_controls hb hK hsp
  have hL := one_le_distortion n
  have hρΛ : 4 * distortion n * ρ ≤ uniformStageBallRadius n r := by
    have h := mul_le_mul_of_nonneg_left hρr (by linarith : (0 : ℝ) ≤ 4 * distortion n)
    rwa [forwardMassRadius, mul_div_cancel₀ _ (by linarith : (4 : ℝ) * distortion n ≠ 0)] at h
  exact D.exists_pos_density_limit_forward_of_stage u hemb hν hφ hvc hvu hρ hm hL hρΛ
    ((uniformStageBallRadius_le_room n hr).trans hρ₀) hspace hdist
    (D.exists_eventually_le_measure_ball_slice_center_of_le hρ hδ₃ hS3 hmm₃) hΔ hΔf hΔw

/-- **UC3 with the strong maximum principle: positivity up to the forward time** (the hypothesis
`hpos` of CP-M.4, `Realization.exists_shrink_restrict_massPos`, with `O = C(c)` and `b = Δ`).
Under the hypotheses of `exists_pos_density_limit_forward`, with IC-45's smoothness, conjugate
heat equation and nonnegativity of `v`, `v > 0` on `((s + t)/2, Δ] × C(c)`, `C(c)` the connected
component of the centre: one positive value at `(Δ, q)`, `q ∈ C(c)`, propagates backward on the
open preconnected set `C(c)` (`LocalFlowLimit.pos_of_density_limit_pos`). `C(c)` is open and
closed (`isOpen_connectedComponent`, `isClosed_connectedComponent`), so `closure C(c) = C(c)` and
CP-M.4 applies with `O = C(c)`, any `a ∈ ((s + t)/2, 0)` and `b = Δ`. -/
theorem density_limit_pos_forward (D : Realization P C J H L τ xInf xs)
    (hb : ∀ i, (c i).Bounds r α)
    (hK : IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (r / 4)))
    (hsp : riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (uniformSpaceRadius n r) ⊆ D.space)
    (hρ₀ : uniformRoomRadius n r ≤ D.ρ₀)
    (u : ∀ i, ℝ → baseBall (c i).metric (c i).time (c i).point r → ℝ)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
          (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞ v
      (Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q) →
      IsCompact K → TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    (hvpde : ∀ σ ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3), ∀ x : L.domain,
      HasDerivAt (fun σ' => v (σ', x.val))
        (-(Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (L.limit σ)) (L.limit σ)
            (fun z : L.domain => v (σ, z.val)) x -
          Geometry.Curvature.metricScalarAt (L.limit σ) x * v (σ, x.val))) σ)
    (hv0 : ∀ z ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q), 0 ≤ v z)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ forwardMassRadius n r)
    {m₃ : ℝ≥0∞} {δ₃ : ℝ} (hδ₃ : 0 < δ₃)
    (hS3 : ∀ (s' : (P none).times) (hsT : s' ≤ xInf.time), (xInf.time : ℝ) - s' < δ₃ →
      ∀ z : (P none).flow.Slice s', (P none).flow.IsHCenter H s' xInf.time hsT xInf.point z →
        m₃ ≤ ((P none).conjugate.probability s' : Measure _) (ball z (ρ / 4)))
    {m : ℝ} (hm : 0 < m) (hmm₃ : ENNReal.ofReal m < m₃)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔf : Δ ≤ forwardMassTime.{u} H (uniformStageBallRadius n r) ρ m)
    (hΔw : (xInf.time : ℝ) + Δ < D.hi) :
    ∀ σ ∈ Ioc ((-(r ^ 2) + r ^ 2 / 3) / 2) Δ,
      ∀ q ∈ connectedComponent (⟨L.center, L.center_mem⟩ : L.domain), 0 < v (σ, q.val) := by
  have : LocallyConnectedSpace L.domain :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) L.domain
  obtain ⟨q₀, ⟨-, hq₀⟩, hpos⟩ := D.exists_pos_density_limit_forward hb hK hsp hρ₀ u hemb hν hφ
    hv.continuousOn hvu hρ hρr hδ₃ hS3 hm hmm₃ hΔ hΔf hΔw
  have hσ₁ : Δ ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) := by
    have h := D.sub_time_mem_Ioo (show (xInf.time : ℝ) + Δ ∈ Ioo D.lo D.hi from
      ⟨by linarith [D.time_mem.1], hΔw⟩)
    rwa [add_sub_cancel_left] at h
  exact L.pos_of_density_limit_pos hv hvpde hv0 isOpen_connectedComponent
    isPreconnected_connectedComponent hσ₁ hq₀ hpos

/-- **UC3 from a stage mass** (the `r_*(α)` lane, RS-D0). `exists_pos_density_limit_forward` with
the mass input S4X of `X^∞` (`hS3`, `m₃`) replaced by a stage mass bound `hS4` at radius `ρ`:
for good times `w` slightly before `t(x_∞)` and all large `k`, the stage conjugate heat measures
give the balls of radius `ρ` about the stage points of the centre at least the mass `m`. Then for
every `Δ ∈ (0, forwardMassTime H (uniformStageBallRadius n r) ρ m]` with `t(x_∞) + Δ < hi`,
`v(Δ, q) > 0` at some point `q` of `closure M' ∩ C(c)`. -/
theorem exists_pos_density_limit_forward_of_stageMass (D : Realization P C J H L τ xInf xs)
    (hb : ∀ i, (c i).Bounds r α)
    (hK : IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (r / 4)))
    (hsp : riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (uniformSpaceRadius n r) ⊆ D.space)
    (hρ₀ : uniformRoomRadius n r ≤ D.ρ₀)
    (u : ∀ i, ℝ → baseBall (c i).metric (c i).time (c i).point r → ℝ)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
          (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v
      (Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q) →
      IsCompact K → TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ forwardMassRadius n r) {m : ℝ} (hm : 0 < m)
    (hS4 : ∃ δ : ℝ, 0 < δ ∧ ∀ w (hg : D.IsGoodTime w), w < (xInf.time : ℝ) →
      (xInf.time : ℝ) - w < δ → ∀ᶠ k in atTop,
        ENNReal.ofReal m ≤ ((P (some (D.idx k))).conjugate.probability
          ⟨w, D.times_some k hg.1⟩ : Measure _)
          (ball (D.slice k hg.1 ⟨L.center, L.center_mem⟩) ρ))
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔf : Δ ≤ forwardMassTime.{u} H (uniformStageBallRadius n r) ρ m)
    (hΔw : (xInf.time : ℝ) + Δ < D.hi) :
    ∃ q ∈ closure D.space ∩ connectedComponent (⟨L.center, L.center_mem⟩ : L.domain),
      0 < v (Δ, q.val) := by
  obtain ⟨hspace, hdist⟩ := D.forward_stage_controls hb hK hsp
  have hL := one_le_distortion n
  have hρΛ : 4 * distortion n * ρ ≤ uniformStageBallRadius n r := by
    have h := mul_le_mul_of_nonneg_left hρr (by linarith : (0 : ℝ) ≤ 4 * distortion n)
    rwa [forwardMassRadius, mul_div_cancel₀ _ (by linarith : (4 : ℝ) * distortion n ≠ 0)] at h
  exact D.exists_pos_density_limit_forward_of_stage u hemb hν hφ hvc hvu hρ hm hL hρΛ
    ((uniformStageBallRadius_le_room n hr).trans hρ₀) hspace hdist hS4 hΔ hΔf hΔw

/-- **UC3 from a stage mass, with the strong maximum principle** (the `r_*(α)` lane, RS-D0).
`density_limit_pos_forward` with the mass input of `X^∞` replaced by the stage mass bound `hS4`
of `exists_pos_density_limit_forward_of_stageMass`: `v > 0` on `((s + t)/2, Δ] × C(c)`. -/
theorem density_limit_pos_forward_of_stageMass (D : Realization P C J H L τ xInf xs)
    (hb : ∀ i, (c i).Bounds r α)
    (hK : IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (r / 4)))
    (hsp : riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (uniformSpaceRadius n r) ⊆ D.space)
    (hρ₀ : uniformRoomRadius n r ≤ D.ρ₀)
    (u : ∀ i, ℝ → baseBall (c i).metric (c i).time (c i).point r → ℝ)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
          (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞ v
      (Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q) →
      IsCompact K → TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    (hvpde : ∀ σ ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3), ∀ x : L.domain,
      HasDerivAt (fun σ' => v (σ', x.val))
        (-(Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (L.limit σ)) (L.limit σ)
            (fun z : L.domain => v (σ, z.val)) x -
          Geometry.Curvature.metricScalarAt (L.limit σ) x * v (σ, x.val))) σ)
    (hv0 : ∀ z ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q), 0 ≤ v z)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ forwardMassRadius n r) {m : ℝ} (hm : 0 < m)
    (hS4 : ∃ δ : ℝ, 0 < δ ∧ ∀ w (hg : D.IsGoodTime w), w < (xInf.time : ℝ) →
      (xInf.time : ℝ) - w < δ → ∀ᶠ k in atTop,
        ENNReal.ofReal m ≤ ((P (some (D.idx k))).conjugate.probability
          ⟨w, D.times_some k hg.1⟩ : Measure _)
          (ball (D.slice k hg.1 ⟨L.center, L.center_mem⟩) ρ))
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔf : Δ ≤ forwardMassTime.{u} H (uniformStageBallRadius n r) ρ m)
    (hΔw : (xInf.time : ℝ) + Δ < D.hi) :
    ∀ σ ∈ Ioc ((-(r ^ 2) + r ^ 2 / 3) / 2) Δ,
      ∀ q ∈ connectedComponent (⟨L.center, L.center_mem⟩ : L.domain), 0 < v (σ, q.val) := by
  have : LocallyConnectedSpace L.domain :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) L.domain
  obtain ⟨q₀, ⟨-, hq₀⟩, hpos⟩ := D.exists_pos_density_limit_forward_of_stageMass hb hK hsp hρ₀ u
    hemb hν hφ hv.continuousOn hvu hρ hρr hm hS4 hΔ hΔf hΔw
  have hσ₁ : Δ ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) := by
    have h := D.sub_time_mem_Ioo (show (xInf.time : ℝ) + Δ ∈ Ioo D.lo D.hi from
      ⟨by linarith [D.time_mem.1], hΔw⟩)
    rwa [add_sub_cancel_left] at h
  exact L.pos_of_density_limit_pos hv hvpde hv0 isOpen_connectedComponent
    isPreconnected_connectedComponent hσ₁ hq₀ hpos

end Chart

end Realization

end Lemma923Map

end Bamler.MetricFlow.SmoothConvergence

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterTerminal

/-!
# Local smooth limits from the bounds of Definition 9.20

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4:
the first step of the proof of Lemma 9.23 (`Lem_smooth_conv_local`), the extraction of a local
smooth limit of the flows around points `x_i` satisfying the bounds of Definition 9.20, through
DifferentialGeometry's local Hamilton compactness theorem (adapter
`RicciFlow.Geometry.LocalFlowLimitAdapter`).

## Chart data

`ChartFlow n` is a smooth Ricci flow on a manifold of dimension `n` with a base point and a base
time; `ChartFlow.Bounds c r α` are the bounds of Definition 9.20 in one chart at scale `r`: the
flow is smooth on the two-sided window `[t - r², t + r²]`, the ball `B_{g_t}(y, r)` is relatively
compact, `|Rm| ≤ r⁻²` on it over the window, and `|B_{g_t}(y, r/2)| ≥ α`. (The volume is taken on
the half ball: the local Bishop–Gromov inequality on a relatively compact ball compares radii below
`r`. In a Ricci flow spacetime a lower bound for `|B(x_i, r)|` gives one for `|B(x_i, r/2)|` by
Bishop–Gromov at the endpoint; this is part of `ChartRealizationK`.) A regular chart `ψ` with a
chart point `y` and a time gives `RegularChart.toChartFlow`, of dimension `ψ.dim`;
`ChartFlow.castDim` transports along `ψ.dim = n` (the dimension of a regular chart is a field, so a
sequence of charts of one dimension needs the cast), and `ChartFlow.bounds_cast` shows the bounds
are unchanged.

## Results

- `exists_localFlowLimit_of_chartFlows`: **charts satisfying the bounds of Definition 9.20 have a
  locally smoothly convergent subsequence (unconditional).** For `n ≥ 1`, `r, α > 0`, the flows
  restricted to the base balls `B_{g_i(t_i)}(y_i, r)` (`baseBall`) and shifted in time
  (`ballSolution`, `σ ↦ g_i(σ + t_i)`) converge, along a subsequence, locally smoothly on the
  two-sided window `[-r²/3, r²/3]` (`LocalFlowLimit`), on a relatively compact neighbourhood whose
  images contain the closed balls of radius `r₂/8` of `g_i(t_i + r²/3)` about the base points,
  `r₂ = terminalRadius n r`. The radii depend only on `n` and `r`. The terminal-time hypotheses of
  the engine come from `LocalFlowLimitAdapterTerminal` (metric equivalence on the base ball and
  the local Bishop–Gromov inequality of `LocalFlowLimitAdapterBishopGromov`).
- `Witness.exists_localFlowLimit`: **from Definition 9.20 to a local limit.** For a witness of
  smooth convergence at `x_∞` with `t(x_∞) < sup I^∞`, modulo `ChartRealizationK` (status **K**), a
  subsequence of regular charts around the `x_i` with the bounds of Definition 9.20 exists, and for
  nonzero dimension it has a local smooth limit.

## The named statement (status K)

`ChartRealizationK`: an unscathed two-sided parabolic ball `P(x_i; r) ⊆ R^i` is, after shrinking
the scale, the image of one regular chart (the flow of `∂_t` on the slice ball, a product chart of
the Ricci flow spacetime `R^i`), the dimensions are bounded (journal Proposition 9.18, `n ≤ H/4`),
so one dimension occurs infinitely often, and the shrunken ball keeps a volume lower bound
(Bishop–Gromov). The slices of a Ricci flow spacetime as smooth manifolds, and Proposition 9.18,
are not formalized in the repository.

## Lemma 9.23 with the V-9 correction (status O)

`Lemma923DomainCorrected` states the first assertion of Lemma 9.23 as corrected by V-9
(the project notes, Claim 1): `x_∞ ∈ R^∞`, and there is an open
`U ∋ x_∞` with `U ⊆ R^∞ ∩ R*`, which lies below `t_max` when `t(x_∞) < t_max`. The printed final
assertion (`P(x_∞; r_*) ⊆ U` with a universal `r_*(α)`) is false at `t_max` (V-9's example `E`) and
is not stated. Proving `x_∞ ∈ R^∞` needs conditions (4) and (5) of a regular chart for the limit,
i.e. the convergence of heat flows and conjugate heat kernels under the local smooth convergence
(Theorem 9.21(b), (e), (f)), which is not available.
-/

open Set Filter MeasureTheory Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

/-- **A smooth Ricci flow chart of dimension `n` with a base point and a base time**: a manifold
modelled on `ℝⁿ` (Hausdorff, σ-compact), a metric family, a point and a time. -/
structure ChartFlow (n : ℕ) where
  /-- The chart manifold. -/
  Carrier : Type u
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace Carrier]
  /-- Its charts, modelled on `ℝⁿ`. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) Carrier]
  /-- It is a smooth manifold. -/
  [isManifold : IsManifold (𝓡 n) ∞ Carrier]
  /-- It is Hausdorff. -/
  [t2Space : T2Space Carrier]
  /-- It is σ-compact. -/
  [sigmaCompactSpace : SigmaCompactSpace Carrier]
  /-- The metric family. -/
  metric : ℝ → SmoothRiemannianMetric (𝓡 n) Carrier
  /-- The base point. -/
  point : Carrier
  /-- The base time. -/
  time : ℝ

attribute [instance] ChartFlow.topologicalSpace ChartFlow.chartedSpace ChartFlow.isManifold
  ChartFlow.t2Space ChartFlow.sigmaCompactSpace

namespace ChartFlow

variable {n : ℕ}

/-- **The bounds of Definition 9.20 in one chart** at scale `r` with volume bound `α`: the flow is
a smooth Ricci flow on the two-sided window `[t - r², t + r²]`, the ball `B_{g_t}(y, r)` is
relatively compact, `|Rm| ≤ r⁻²` on it over the window, and `|B_{g_t}(y, r/2)| ≥ α`. -/
structure Bounds (c : ChartFlow.{u} n) (r α : ℝ) : Prop where
  /-- Smooth Ricci flow on the two-sided window. -/
  isRicciFlowOn : IsRicciFlowOn c.metric (Icc (c.time - r ^ 2) (c.time + r ^ 2))
  /-- The ball `B_{g_t}(y, r)` is relatively compact. -/
  isCompact_closure : IsCompact (closure (riemannianBallOf (c.metric c.time) c.point r))
  /-- `|Rm| ≤ r⁻²` on the ball over the window. -/
  curvature : ∀ s ∈ Icc (c.time - r ^ 2) (c.time + r ^ 2),
    ∀ z ∈ riemannianBallOf (c.metric c.time) c.point r, curvDerivNorm 0 (c.metric s) z ≤ (r ^ 2)⁻¹
  /-- `|B_{g_t}(y, r/2)| ≥ α`. -/
  volume : ENNReal.ofReal α ≤ riemannianVolumeMeasure (𝓡 n) c.Carrier (c.metric c.time)
    (riemannianBallOf (c.metric c.time) c.point (r / 2))

/-- Transport of a chart flow along an equality of dimensions. -/
def castDim {d : ℕ} (h : d = n) (c : ChartFlow.{u} d) : ChartFlow.{u} n :=
  h ▸ c

/-- The bounds are unchanged by the transport along an equality of dimensions. -/
theorem bounds_cast {d : ℕ} (h : d = n) (c : ChartFlow.{u} d) {r α : ℝ} :
    (c.castDim h).Bounds r α ↔ c.Bounds r α := by
  subst h
  rfl

/-- The base time is unchanged by the transport. -/
@[simp] theorem time_cast {d : ℕ} (h : d = n) (c : ChartFlow.{u} d) :
    (c.castDim h).time = c.time := by
  subst h
  rfl

end ChartFlow

/-- The chart flow of a regular chart `ψ` at the chart point `y` and the time `t`. -/
def _root_.Bamler.MetricFlow.RegularChart.toChartFlow {I : Set ℝ} {F : MetricFlow.{u} I}
    (ψ : F.RegularChart) (y : ψ.Carrier) (t : ℝ) : ChartFlow.{u} ψ.dim where
  Carrier := ψ.Carrier
  metric := ψ.metric
  point := y
  time := t

/-- `-τ < τ/3` for `τ > 0`. -/
theorem neg_lt_div_three {τ : ℝ} (hτ : 0 < τ) : -τ < τ / 3 := by
  linarith

/-- **Chart flows satisfying the bounds of Definition 9.20 have a locally smoothly convergent
subsequence.** For `n ≥ 1`, `r, α > 0` and chart flows `c i` with `Bounds r α`, the flows restricted
to the base balls `B_{g_i(t_i)}(y_i, r)` and shifted in time, `σ ↦ g_i(σ + t_i)`, subconverge
locally smoothly on the two-sided window `[-r²/3, r²/3]` (`LocalFlowLimit`, window
`[(-r² + r²/3)/2, r²/3]`, see `window_shift`), on a relatively compact neighbourhood whose images
contain the closed balls of radius `r₂/8` of `g_i(t_i + r²/3)` about the base points, with
`r₂ = terminalRadius n r`. -/
theorem exists_localFlowLimit_of_chartFlows {n : ℕ} [NeZero n] (c : ℕ → ChartFlow.{u} n)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (hb : ∀ i, (c i).Bounds r α) :
    Nonempty (LocalFlowLimit (M := fun i => baseBall (c i).metric (c i).time (c i).point r)
      (fun i => (ballSolution (c i).metric (c i).time (c i).point r (r ^ 2)
        (pow_pos hr 2)).base.metric)
      (fun i => baseBallCenter (c i).metric (c i).time (c i).point hr)
      (neg_lt_div_three (pow_pos hr 2)) (terminalRadius n r / 8)
      (3 * terminalRadius n r / 2)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨hfin.symm ▸ NeZero.ne n⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hr₂ : 0 < terminalRadius n r := terminalRadius_pos n hr
  have hsLr₂ := sqrt_distortion_mul_terminalRadius n r
  have hsL1 := one_le_sqrt_distortion n
  have hr₂le : terminalRadius n r ≤ r / 2 := by nlinarith
  have hac : (terminalRadius n r / 4) ^ 4 * ((r ^ 2)⁻¹) ^ 2 ≤ 1 := by
    have heq : (terminalRadius n r / 4) ^ 4 * ((r ^ 2)⁻¹) ^ 2 =
        (terminalRadius n r / 4 / r) ^ 4 := by
      field_simp
    rw [heq]
    exact pow_le_one₀ (by positivity) ((div_le_one hr).2 (by linarith))
  refine exists_localFlowLimit_of_solutions (E := EuclideanSpace ℝ (Fin n))
    (M := fun i => baseBall (c i).metric (c i).time (c i).point r)
    (fun i => ballSolution (c i).metric (c i).time (c i).point r (r ^ 2) hr2)
    (fun i => isSolutionOn_ballSolution hr2 (hb i).isRicciFlowOn)
    (fun i => baseBallCenter (c i).metric (c i).time (c i).point hr)
    (neg_lt_div_three hr2) (fun _ hσ => ⟨hσ.1, by linarith [hσ.2]⟩)
    (fun _ hσ => ⟨hσ.1, by linarith [hσ.2]⟩) (by positivity) (by positivity) (by linarith)
    (terminalVolumeConstant_pos (NeZero.ne n) hr hα) (by positivity) hac
    (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i v hv x _ => ?_)
    (Eventually.of_forall fun i x hx => ?_)
  · have h := isCompact_closedBall_ballSolution hr (hb i).isRicciFlowOn (hb i).isCompact_closure
      (hb i).curvature (R := 3 * terminalRadius n r / 2) (by rw [hfin]; nlinarith)
    exact h
  · exact curvDerivNorm_ballSolution_le hr (hb i).curvature ⟨hv.1, by linarith [hv.2]⟩ x
  · have h := allCentre_volume_ballSolution hr hα.le (hb i).isRicciFlowOn (hb i).isCompact_closure
      (hb i).curvature (hb i).volume x (by rw [hfin]; exact hx)
    rw [hfin] at h
    rw [hfin]
    exact h

/-- **The named statement `ChartRealizationK` (status K): Definition 9.20 is realized in regular
charts.** In the setting of Section 9.4, for a witness of smooth convergence at `x_∞` with
`t(x_∞) < sup I^∞`, there are a dimension `n` and `r, α > 0` such that, for infinitely many `k`,
some regular chart `ψ` of `X^k` of dimension `n` passes through `x_k` at a chart point `y` and its
chart flow at `(y, t(x_k))` satisfies the bounds of Definition 9.20 at scale `r` with volume `α`.
See the module docstring for the mathematical argument and what is missing. -/
def ChartRealizationK : Prop :=
  ∀ (I : Option ℕ → Set ℝ) (P : ∀ o, MetricFlowPair.{u} (I o)) (A : Set ℝ)
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ) (H : ℝ≥0),
    Setting P C J H →
    ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hcompat : RegularPartsCompatible P) (xInf : (P none).flow.SpaceTime)
      (w : Witness C J hI hIn hcompat xInf), (∃ s ∈ I none, (xInf.time : ℝ) < s) →
      ∃ (n : ℕ) (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ᶠ k in atTop,
        ∃ (ψ : (P (some k)).flow.RegularChart) (hn : ψ.dim = n) (y : ψ.Carrier)
          (ht : ((w.point k).time : ℝ) ∈ ψ.times),
          ψ.toSpaceTime (y, ⟨_, ht⟩) = w.point k ∧
            ((ψ.toChartFlow y (w.point k).time).castDim hn).Bounds r α

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **From Definition 9.20 to a local smooth limit** (modulo `ChartRealizationK`). In the setting
of Section 9.4, let the convergence be smooth at `x_∞` (witness `w`) with `t(x_∞) < sup I^∞`. Then
there are a dimension `n`, `r, α > 0`, a subsequence `φ₀` and regular charts of `X^{φ₀ k}` through
`x_{φ₀ k}` whose chart flows `c k` satisfy the bounds of Definition 9.20; if `n ≠ 0`, the chart
flows restricted to the base balls and shifted in time subconverge locally smoothly on the
two-sided window `[-r²/3, r²/3]` (`LocalFlowLimit`). -/
theorem Witness.exists_localFlowLimit (hK1 : ChartRealizationK.{u, v}) {H : ℝ≥0}
    (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (α : ℝ), 0 < α ∧ ∃ (φ₀ : ℕ → ℕ) (c : ℕ → ChartFlow.{u} n),
      StrictMono φ₀ ∧
      (∀ k, (c k).Bounds r α ∧ ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n)
        (y : ψ.Carrier) (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (y, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          c k = (ψ.toChartFlow y (w.point (φ₀ k)).time).castDim hn) ∧
      (n ≠ 0 → Nonempty (LocalFlowLimit
        (M := fun k => baseBall (c k).metric (c k).time (c k).point r)
        (fun k => (ballSolution (c k).metric (c k).time (c k).point r (r ^ 2)
          (pow_pos hr 2)).base.metric)
        (fun k => baseBallCenter (c k).metric (c k).time (c k).point hr)
        (neg_lt_div_three (pow_pos hr 2)) (terminalRadius n r / 8)
        (3 * terminalRadius n r / 2))) := by
  obtain ⟨n, r, α, hr, hα, hfreq⟩ := hK1 I P A C J H hS hI hIn hcompat xInf w hlt
  obtain ⟨φ₀, hφ₀, hφ₀k⟩ := extraction_of_frequently_atTop hfreq
  choose ψ hn y ht happ hb using hφ₀k
  let c : ℕ → ChartFlow.{u} n := fun k =>
    ((ψ k).toChartFlow (y k) (w.point (φ₀ k)).time).castDim (hn k)
  refine ⟨n, r, hr, α, hα, φ₀, c, hφ₀, fun k => ⟨hb k, ψ k, hn k, y k, ht k, happ k, rfl⟩,
    fun hn0 => ?_⟩
  have : NeZero n := ⟨hn0⟩
  exact exists_localFlowLimit_of_chartFlows c hr hα hb

/-- **Lemma 9.23, first assertion, with the V-9 correction (status O, not proved).** In the
setting of Section 9.4, if the convergence is smooth at `x_∞`, then `x_∞ ∈ R^∞` and there is an
open `U ∋ x_∞` (natural topology) with `U ⊆ R^∞` and `U ⊆ R*`; when `t(x_∞) < sup I^∞`, `U` lies
below `sup I^∞` (V-9, Claim 1: `U` must be built over `I' ∖ {t_max}`). The printed final assertion
of Lemma 9.23 is false at `t_max` and is not stated. -/
def Lemma923DomainCorrected : Prop :=
  ∀ (I : Option ℕ → Set ℝ) (P : ∀ o, MetricFlowPair.{u} (I o)) (A : Set ℝ)
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ) (H : ℝ≥0),
    Setting P C J H →
    ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hcompat : RegularPartsCompatible P) (xInf : (P none).flow.SpaceTime),
      IsSmoothAt C J hI hIn hcompat xInf →
      xInf ∈ (P none).flow.regularPart ∧
        ∃ U : Set (P none).flow.SpaceTime, IsOpen U ∧ xInf ∈ U ∧
          U ⊆ (P none).flow.regularPart ∧ U ⊆ smoothSet C J hI hIn hcompat ∧
          ((∃ s ∈ I none, (xInf.time : ℝ) < s) → ∀ z ∈ U, ∃ s ∈ I none, (z.time : ℝ) < s)

end Bamler.MetricFlow.SmoothConvergence

end

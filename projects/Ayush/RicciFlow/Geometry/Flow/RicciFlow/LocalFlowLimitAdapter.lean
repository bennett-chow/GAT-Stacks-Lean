/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalMetricExtraction
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.ConnectedComponentVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ComponentBallTransfer
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
import RicciFlow.Geometry.RicciFlowSolution

/-!
# The local flow-limit adapter: non-complete, pointed, local Hamilton compactness

DifferentialGeometry's local Hamilton compactness theorem
`exists_local_flow_limit_of_curvature_bound_and_volume_lower_bound` (namespace
`DifferentialGeometry.PDE.RicciFlow`, module
`Geometry/Flow/RicciFlow/Compactness/Limits/LocalMetricExtraction`) extracts a smooth local limit
from a sequence of Ricci flows on **connected** manifolds packaged as a `PointedRiemannianSeq`
and `SolutionOn` over one common time interval, with a curvature bound on a terminal ball and an
all-centre volume lower bound. It proves the Shi estimates internally.
This file is the adapter used for Bamler's Section 9.4 (Definition 9.20, Lemma 9.23): it accepts
arbitrary (not necessarily connected, not necessarily complete) Hausdorff, σ-compact manifolds
modelled on a finite-dimensional inner product space `E` of dimension `n ≥ 1` (for Bamler's regular
charts `E = ℝⁿ`, model `𝓡 n = 𝓘(ℝ, ℝⁿ)`).

## Main results

- `LocalFlowLimit`: the output, as a structure. A strictly increasing subsequence `sub`, a limit
  manifold `Q` with metric `metric`, a relatively compact open `domain ∋ center`, partial
  diffeomorphisms `chart k : Q ⇀ M_{sub k}` (into the connected component of the base point, an
  open submanifold) sending `center` to the base point, capturing the closed `r`-ball and
  landing in the closed `R/4`-ball of the terminal metric, the pulled-back metric families, and a
  limit Ricci flow on `domain` over `[(s + t)/2, t]` to which the pulled-back families converge in
  every `C^m` norm, uniformly on compact sets and in time.
- `exists_localFlowLimit_of_solutions`: **the adapter for DifferentialGeometry solutions** over a
  common time interval. The connected components are taken inside
  (`PointedRiemannianSeq.connectedComponent`, `isSolutionOn_restrict_connCompOpen`); curvature is
  bounded by `curvDerivNorm 0 ≤ K`, Bamler's `|Rm| ≤ K`.
- `exists_localFlowLimit_of_isRicciFlowOn`: the same for the repository's smooth Ricci flows
  `IsRicciFlowOn g (Icc s t)` (the Ricci flows of Bamler's regular charts), through the bridge
  `IsRicciFlowOn.isSolutionOn_closed`.
- `exists_localFlowLimit_of_isRicciFlowOn_shift`: **varying base times and the two-sided
  window.** Flows `g_i` that are smooth Ricci flows on `[t_i - τ, t_i + τ]` are shifted in time
  (`σ ↦ g_i(σ + t_i)`, DifferentialGeometry's `SolutionOn.timeShift` and `timeRestrict`) and the
  engine is run with terminal time `τ/3` and initial time `-τ`. The limit then lives on
  `[-τ/3, τ/3]`, a two-sided window around the base times. The engine only produces the upper half
  `[(s + t)/2, t]` of its window, which is why the terminal time is placed after the base time.

## Hypotheses at the terminal time

The engine's ball, curvature and volume hypotheses are stated at the terminal time `t` of the
window (in the shifted form, at `t_i + τ/3`). Passing from Bamler's data at the base time `t_i`
(a relatively compact ball `B_{g_{t_i}}(x_i, r)` with `|B| ≥ α` and `|Rm| ≤ r⁻²` on the two-sided
parabolic ball) to the terminal time is the content of `LocalFlowLimitAdapterBishopGromov` (local
Bishop–Gromov and the uniform all-centre bound) and `LocalFlowLimitAdapterTerminal` (the flow
restricted to the base ball, with the engine's hypotheses at the terminal time).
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

/-- The midpoint of `[s, t]` lies below `t`. -/
theorem midpoint_le {s t : ℝ} (hst : s < t) : (s + t) / 2 ≤ t := by
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

/-- **A local smooth flow limit** of the metric families `g i` on `M i` around the base points
`y i`, for the window `[s, t]`, the capture radius `r` and the ball radius `R`.

- `sub` is the subsequence; `Q` the limit manifold (modelled on `E`, Hausdorff, second
  countable) with metric `metric`;
- `domain` is a relatively compact open subset of `Q` containing `center`;
- `chart k` is a partial diffeomorphism from `Q` into the connected component of `y (sub k)` (an
  open submanifold of `M (sub k)`, `connectedComponentOpen`) whose source contains the closure of
  `domain`; it sends `center` to `y (sub k)`; the image of `domain` contains the closed `r`-ball
  of the terminal metric `g (sub k) t` and the image of its closure lies in the closed `R/4`-ball;
- `pullback k v` is the pull-back of `g (sub k) v` to `domain` by `chart k`;
- `limit` is a Ricci flow on `domain` over `[(s + t)/2, t]` (a DifferentialGeometry solution)
  equal to `metric` at the terminal time;
- `tendsto`: for every compact `K ⊆ domain` and every order `m`, the `C^m` distance (measured with
  `metric`) between `pullback k v` and `limit v` on `K` tends to zero, uniformly in
  `v ∈ [(s + t)/2, t]`. -/
structure LocalFlowLimit (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (y : ∀ i, M i)
    {s t : ℝ} (hst : s < t) (r R : ℝ) where
  /-- The subsequence. -/
  sub : ℕ → ℕ
  /-- The subsequence is strictly increasing. -/
  strictMono_sub : StrictMono sub
  /-- The limit manifold. -/
  Q : Type
  /-- The topology of the limit manifold. -/
  [topologicalSpace : TopologicalSpace Q]
  /-- The charts of the limit manifold, modelled on `E`. -/
  [chartedSpace : ChartedSpace E Q]
  /-- The limit manifold is smooth. -/
  [isManifold : IsManifold 𝓘(ℝ, E) ∞ Q]
  /-- The limit manifold is Hausdorff. -/
  [t2Space : T2Space Q]
  /-- The limit manifold is second countable. -/
  [secondCountableTopology : SecondCountableTopology Q]
  /-- The terminal limit metric. -/
  metric : SmoothRiemannianMetric 𝓘(ℝ, E) Q
  /-- The open domain of convergence. -/
  domain : Opens Q
  /-- The limit base point. -/
  center : Q
  /-- The partial diffeomorphisms into the connected components of the base points. -/
  chart : ∀ k,
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (sub k))) ∞
  /-- The domain is relatively compact. -/
  isCompact_closure_domain : IsCompact (closure (domain : Set Q))
  /-- The base point lies in the domain. -/
  center_mem : center ∈ domain
  /-- The closure of the domain lies in the source of every chart. -/
  closure_subset_source : ∀ k, closure (domain : Set Q) ⊆ (chart k).source
  /-- The charts send the limit base point to the base points. -/
  chart_center : ∀ k, ((chart k center : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (sub k))) :
    M (sub k)) = y (sub k)
  /-- The image of the domain contains the closed `r`-ball of the terminal metric. -/
  closedBall_subset : ∀ k, riemannianClosedBallOf (g (sub k) t) (y (sub k)) r ⊆
    Subtype.val '' (chart k '' (domain : Set Q))
  /-- The image of the closure of the domain lies in the closed `R/4`-ball of the terminal
  metric. -/
  image_subset : ∀ k, Subtype.val '' (chart k '' closure (domain : Set Q)) ⊆
    riemannianClosedBallOf (g (sub k) t) (y (sub k)) (R / 4)
  /-- The pulled-back metric families on the domain. -/
  pullback : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) domain
  /-- The pulled-back families are the pull-backs of `g (sub k)` by the charts. -/
  pullback_inner : ∀ k v (x : domain) (a b : TangentSpace 𝓘(ℝ, E) x),
    (pullback k v).inner x a b =
      ((g (sub k) v).restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (sub k)))).inner
        (chart k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart k) (x : Q) a)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart k) (x : Q) b)
  /-- The limit flow on the domain. -/
  limit : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) domain
  /-- At the terminal time the limit flow is the limit metric. -/
  limit_terminal : limit t = metric.restrictOpen domain
  /-- The limit flow is a Ricci flow on `[(s + t)/2, t]`. -/
  isSolutionOn_limit :
    IsSolutionOn (toSolutionOn limit (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst)))
  /-- `C^∞` convergence on compact subsets of the domain, uniformly on `[(s + t)/2, t]`. -/
  tendsto : ∀ K : Set domain, IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
    ∀ v ∈ Icc ((s + t) / 2) t,
      metricDerivNormSupOn K m (pullback k v) (limit v) (metric.restrictOpen domain) < ε

attribute [instance] LocalFlowLimit.topologicalSpace LocalFlowLimit.chartedSpace
  LocalFlowLimit.isManifold LocalFlowLimit.t2Space LocalFlowLimit.secondCountableTopology

/-- The pointed Riemannian manifold `(M, g, y)` of DifferentialGeometry's compactness theory. -/
def pointed {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (y : N) :
    PointedRiemannianManifold.{u, 0, 0} 𝓘(ℝ, E) where
  M := N
  basepoint := y
  metric := g

/-- The pointed sequence `(M i, g i, y i)`. -/
def pointedSeq (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (y : ∀ i, M i) :
    PointedRiemannianSeq.{u, 0, 0} 𝓘(ℝ, E) where
  obj i := pointed (g i) (y i)

/-- `curvDerivNorm k ≤ K` gives `curvDerivNormSq k ≤ K²`. -/
theorem curvDerivNormSq_le_sq {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) N} {k : ℕ} {x : N} {K : ℝ}
    (h : curvDerivNorm k g x ≤ K) : curvDerivNormSq k g x ≤ K ^ 2 := by
  by_cases h0 : 0 ≤ curvDerivNormSq k g x
  · have h1 : Real.sqrt (curvDerivNormSq k g x) ≤ K := h
    calc curvDerivNormSq k g x = Real.sqrt (curvDerivNormSq k g x) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  · exact (lt_of_not_ge h0).le.trans (sq_nonneg K)

omit [FiniteDimensional ℝ E] in
/-- A point of the closed ball of radius `ρ` about `y` lies in the connected component of `y`. -/
theorem mem_connectedComponentOpen_of_mem_closedBall {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (y : N) {ρ : ℝ} {z : N}
    (hz : z ∈ riemannianClosedBallOf g y ρ) : z ∈ connectedComponentOpen (I := 𝓘(ℝ, E)) y := by
  apply Geometry.Metric.edistOf_ball_subset_connCompOpen (I := 𝓘(ℝ, E)) g y (max ρ 0 + 1)
  exact lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (by linarith [le_max_left ρ 0]))

/-- **The local flow-limit adapter for DifferentialGeometry solutions.** Let `S i` be Ricci flows
(`IsSolutionOn`) on Hausdorff, σ-compact manifolds `M i` modelled on `E`, of dimension
`n = finrank E ≥ 1`, over one time interval `D` containing the window `[s, t]` (regular on
`(s, t)`), with base points `y i`. Let
`0 ≤ r`, `0 < a`, `r + a ≤ R/4`, `κ, K > 0` and `a⁴K² ≤ 1`. Suppose that for large `i`
- the closed ball `B̄_{g_i(t)}(y_i, R)` is compact,
- `|Rm_{g_i(v)}| ≤ K` (`curvDerivNorm 0`) on `B̄_{g_i(t)}(y_i, R)` for `v ∈ [s, t]`, and
- `|B_{g_i(t)}(x, a)| ≥ κ aⁿ` for every centre `x ∈ B̄_{g_i(t)}(y_i, r)`.

Then a subsequence converges locally smoothly to a Ricci flow on `[(s + t)/2, t]`
(`LocalFlowLimit`). Neither connectedness nor completeness of `M i` is assumed: the engine is run
on the connected components of the base points. -/
theorem exists_localFlowLimit_of_solutions [NeZero (Module.finrank ℝ E)] {D : RealTimeInterval}
    (S : ∀ i, SolutionOn (I := 𝓘(ℝ, E)) (M := M i) D) (hS : ∀ i, IsSolutionOn (S i))
    (y : ∀ i, M i) {s t R r a κ K : ℝ} (hst : s < t) (hslab : Icc s t ⊆ D.carrier)
    (hregular : Ioo s t ⊆ D.regular) (hr : 0 ≤ r) (ha : 0 < a) (hra : r + a ≤ R / 4)
    (hκ : 0 < κ) (hK : 0 < K) (hac : a ^ 4 * K ^ 2 ≤ 1)
    (hcompact : ∀ᶠ i in atTop,
      IsCompact (riemannianClosedBallOf ((S i).base.metric t) (y i) R))
    (hcurv : ∀ᶠ i in atTop, ∀ v ∈ Icc s t,
      ∀ x ∈ riemannianClosedBallOf ((S i).base.metric t) (y i) R,
        curvDerivNorm 0 ((S i).base.metric v) x ≤ K)
    (hvol : ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf ((S i).base.metric t) (y i) r,
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure 𝓘(ℝ, E) (M i) ((S i).base.metric t)
        (riemannianBallOf ((S i).base.metric t) x a)) :
    Nonempty (LocalFlowLimit (fun i => (S i).base.metric) y hst r R) := by
  let X0 := pointedSeq (fun i => (S i).base.metric t) y
  let X := X0.connectedComponent
  let U : ∀ i, Opens (M i) := fun i => connectedComponentOpen (I := 𝓘(ℝ, E)) (y i)
  have hUc : ∀ i, IsClosed (U i : Set (M i)) := fun i => isClosed_connectedComponent
  have : ∀ i, SigmaCompactSpace (U i) := fun i => (hUc i).sigmaCompactSpace
  let S' : ∀ i, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj i).M) D :=
    fun i => solutionOnRestrictOpen (S i) (U i)
  have hS' : ∀ i, IsSolutionOn (S' i) := fun i =>
    isSolutionOn_restrict_connCompOpen (S i) (hS i) (y i)
  have hconn : ∀ i, ConnectedSpace (X.obj i).M := fun i => (X0.obj i).connectedComponent_connected
  have hterm : ∀ i, (S' i).base.metric t = (X.obj i).metric := fun _ => rfl
  -- distances in the component are the ambient distances
  have hdist : ∀ i (z w : U i), riemannianEDistOf (((S i).base.metric t).restrictOpen (U i)) z w =
      riemannianEDistOf ((S i).base.metric t) z w := fun i z w =>
    riemannianEDistOf_restrictOpen_of_isClosed _ (U i) (hUc i) z w
  have hball : ∀ i ρ (z : U i), z ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint ρ ↔
      (z : M i) ∈ riemannianClosedBallOf ((S i).base.metric t) (y i) ρ := fun i ρ z => by
    change riemannianEDistOf (((S i).base.metric t).restrictOpen (U i)) ⟨y i, _⟩ z ≤ _ ↔
      riemannianEDistOf ((S i).base.metric t) (y i) z ≤ _
    rw [hdist]
  have hcompact' : ∀ᶠ i in atTop,
      IsCompact (riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint R) := by
    filter_upwards [hcompact] with i hi
    exact (X0.obj i).isCompact_closedBall_connectedComponent R hi
  have hcurv' : ∀ᶠ i in atTop, ∀ v ∈ Icc s t,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint R,
        curvDerivNormSq 0 ((S' i).base.metric v) x ≤ K ^ 2 := by
    filter_upwards [hcurv] with i hi v hv x hx
    refine curvDerivNormSq_le_sq ?_
    exact (curvDerivNorm_restrictOpen ((S i).base.metric v) (U i) 0 x).trans_le
      (hi v hv ((show U i from x) : M i) ((hball i R x).1 hx))
  have hvol' : ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint r,
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure 𝓘(ℝ, E) (X.obj i).M (X.obj i).metric
          (riemannianBallOf (X.obj i).metric x a) := by
    filter_upwards [hvol] with i hi x hx
    exact (hi ((show U i from x) : M i) ((hball i r x).1 hx)).trans_eq
      ((X0.obj i).connectedComponent_ball_volume x a).symm
  obtain ⟨phi, hphi, Q, top, charts, hman, hT2, hsc, gQ, V, q, Phi, G, hV, hq, hsource, hbase,
    hcapture, himage, -, -, L, -, hLmetric, -, rho, hrho, glim, hglim, hsol, hlim⟩ :=
    exists_local_flow_limit_of_curvature_bound_and_volume_lower_bound X S' hS' hconn hr ha hra hκ
      hK hac hst hslab hregular hterm hcompact' hcurv' hvol'
  let := top
  let := charts
  let := hman
  let := hT2
  let := hsc
  refine ⟨{ sub := phi ∘ rho
            strictMono_sub := hphi.comp hrho
            Q := Q
            metric := gQ
            domain := V
            center := q
            chart := fun k => Phi (rho k)
            isCompact_closure_domain := hV
            center_mem := hq
            closure_subset_source := fun k => hsource (rho k)
            chart_center := fun k =>
              congrArg (fun z : U (phi (rho k)) => (z : M (phi (rho k)))) (hbase (rho k))
            closedBall_subset := fun k z hz => ?_
            image_subset := fun k => ?_
            pullback := fun k => (L (rho k)).base.metric
            pullback_inner := fun k v x a b => hLmetric (rho k) v x a b
            limit := glim
            limit_terminal := hglim
            isSolutionOn_limit := hsol
            tendsto := hlim }⟩
  · have hzU : z ∈ U (phi (rho k)) := mem_connectedComponentOpen_of_mem_closedBall _ _ hz
    obtain ⟨w, hw, hwz⟩ := hcapture (rho k) ((hball _ r ⟨z, hzU⟩).2 hz)
    exact ⟨⟨z, hzU⟩, ⟨w, hw, hwz⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hball _ (R / 4) z).1 (himage (rho k) hz)

/-- **The local flow-limit adapter for smooth Ricci flows on a common window.** The same as
`exists_localFlowLimit_of_solutions` for the repository's smooth Ricci flows
`IsRicciFlowOn (g i) (Icc s t)` (the Ricci flows of Bamler's regular charts), through the bridge
`IsRicciFlowOn.isSolutionOn_closed`. -/
theorem exists_localFlowLimit_of_isRicciFlowOn [NeZero (Module.finrank ℝ E)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (y : ∀ i, M i)
    {s t R r a κ K : ℝ} (hst : s < t) (hg : ∀ i, IsRicciFlowOn (g i) (Icc s t))
    (hr : 0 ≤ r) (ha : 0 < a) (hra : r + a ≤ R / 4) (hκ : 0 < κ) (hK : 0 < K)
    (hac : a ^ 4 * K ^ 2 ≤ 1)
    (hcompact : ∀ᶠ i in atTop, IsCompact (riemannianClosedBallOf (g i t) (y i) R))
    (hcurv : ∀ᶠ i in atTop, ∀ v ∈ Icc s t, ∀ x ∈ riemannianClosedBallOf (g i t) (y i) R,
      curvDerivNorm 0 (g i v) x ≤ K)
    (hvol : ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (g i t) (y i) r,
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i t) (riemannianBallOf (g i t) x a)) :
    Nonempty (LocalFlowLimit g y hst r R) :=
  exists_localFlowLimit_of_solutions (fun i => toSolutionOn (g i) (RealTimeInterval.closed s t
    hst.le)) (fun i => (hg i).isSolutionOn_closed hst subset_rfl) y hst subset_rfl subset_rfl hr ha
    hra hκ hK hac hcompact hcurv hvol

/-- The time-shifted solution `σ ↦ g(σ + c)` over `[-τ, τ]` of a smooth Ricci flow on
`[c - τ, c + τ]`, as DifferentialGeometry solution data (`SolutionOn.timeShift` followed by
`SolutionOn.timeRestrict`). -/
def shiftedSolution {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (c τ : ℝ) (hτ : 0 < τ) :
    SolutionOn (I := 𝓘(ℝ, E)) (M := N) (RealTimeInterval.closed (-τ) τ (by linarith)) :=
  ((toSolutionOn g (RealTimeInterval.closed (c - τ) (c + τ) (by linarith))).timeShift
    c).timeRestrict (RealTimeInterval.closed (-τ) τ (by linarith))

omit [FiniteDimensional ℝ E] [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] in
/-- The metric of the shifted solution at time `σ` is `g(σ + c)`. -/
@[simp] theorem shiftedSolution_metric {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (c τ : ℝ) (hτ : 0 < τ) (σ : ℝ) :
    (shiftedSolution g c τ hτ).base.metric σ = g (σ + c) :=
  rfl

omit [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] in
/-- The shifted solution of a smooth Ricci flow on `[c - τ, c + τ]` is a DifferentialGeometry
solution over `[-τ, τ]`. -/
theorem isSolutionOn_shiftedSolution {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {c τ : ℝ} (hτ : 0 < τ)
    (hg : IsRicciFlowOn g (Icc (c - τ) (c + τ))) : IsSolutionOn (shiftedSolution g c τ hτ) :=
  isSolutionOn_timeRestrict (isSolutionOn_timeShift (hg.isSolutionOn_closed (by linarith)
    subset_rfl) c) (fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    (fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)

/-- **Varying base times and the two-sided window.** Let `g i` be smooth Ricci flows on
`[t_i - τ, t_i + τ]`, `τ > 0`, with base points `y i`. In shifted time `σ = t - t_i` the engine
is run on the window `[-τ, τ/3]`, with terminal time `σ = τ/3`, i.e. original time
`t_i + τ/3`. If the closed `R`-ball of `g_i(t_i + τ/3)` about `y_i` is compact, `|Rm| ≤ K` on it
for the original times `[t_i - τ, t_i + τ/3]`, and the all-centre volume bound holds at
`t_i + τ/3`, then the shifted flows `σ ↦ g_i(σ + t_i)` subconverge locally smoothly on the window
`[(-τ + τ/3)/2, τ/3] = [-τ/3, τ/3]` (`window_shift`), a two-sided window around the base
times. -/
theorem exists_localFlowLimit_of_isRicciFlowOn_shift [NeZero (Module.finrank ℝ E)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (y : ∀ i, M i) (t : ℕ → ℝ)
    {τ R r a κ K : ℝ} (hτ : 0 < τ) (hg : ∀ i, IsRicciFlowOn (g i) (Icc (t i - τ) (t i + τ)))
    (hr : 0 ≤ r) (ha : 0 < a) (hra : r + a ≤ R / 4) (hκ : 0 < κ) (hK : 0 < K)
    (hac : a ^ 4 * K ^ 2 ≤ 1)
    (hcompact : ∀ᶠ i in atTop,
      IsCompact (riemannianClosedBallOf (g i (τ / 3 + t i)) (y i) R))
    (hcurv : ∀ᶠ i in atTop, ∀ v ∈ Icc (-τ) (τ / 3),
      ∀ x ∈ riemannianClosedBallOf (g i (τ / 3 + t i)) (y i) R,
        curvDerivNorm 0 (g i (v + t i)) x ≤ K)
    (hvol : ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (g i (τ / 3 + t i)) (y i) r,
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i (τ / 3 + t i))
        (riemannianBallOf (g i (τ / 3 + t i)) x a)) :
    Nonempty (LocalFlowLimit (fun i σ => g i (σ + t i)) y
      (show -τ < τ / 3 by linarith) r R) :=
  exists_localFlowLimit_of_solutions (fun i => shiftedSolution (g i) (t i) τ hτ)
    (fun i => isSolutionOn_shiftedSolution hτ (hg i)) y (show -τ < τ / 3 by linarith)
    (fun _ hσ => ⟨hσ.1, by linarith [hσ.2]⟩) (fun _ hσ => ⟨hσ.1, by linarith [hσ.2]⟩) hr ha hra
    hκ hK hac hcompact hcurv hvol

/-- The convergence window of the shifted adapter is the two-sided window `[-τ/3, τ/3]`. -/
theorem window_shift (τ : ℝ) : Icc ((-τ + τ / 3) / 2) (τ / 3) = Icc (-(τ / 3)) (τ / 3) := by
  congr 1
  ring

end RicciFlow.Geometry.LocalFlowLimitAdapter

end

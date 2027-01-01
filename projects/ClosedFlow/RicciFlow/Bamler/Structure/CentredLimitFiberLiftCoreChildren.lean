/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberLiftChildren
import RicciFlow.Bamler.Structure.CentredBaseKernelChartSliceIdentification

/-! # Child (c-ii) of 7a-4(i), the fiber lift core, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7139–7142 (`Lem_conv_P_star`, line 7141); Bamler II, arXiv:2008.09298v2, Theorem 9.31.

`centredLimitFiberLiftCore_of_children` proves the frozen `CentredLimitFiberLiftCoreStatement`
(`CentredLimitFiberLiftChildren.lean`) over two named children, following the cut
(i)/(ii)/(iii) of its docstring; child (ii) is proved here, so
`centredLimitFiberLiftCore_of_lift` rests on child (i) alone:

* (i) `ChartwiseFiberPathLiftStatement` (generic, no rows, open): on a manifold `N`, scalar
  families `Fₙ`, smooth on open sets `Uₙ` exhausting `N`, converging in `C^∞` on compacts of
  every atlas chart to a smooth `f`, lift a smooth curve `γ` in `{f = 0}` along which `f` is
  submersive to smooth curves `σₙ` in `{Fₙ = 0}` from given points `qₙ → γ 0` of `{Fₙ = 0}`,
  inside one compact set, with one `g`-speed bound on `[0, 1]`, and `σₙ 1 → γ 1`;
* (ii) `SliceConvergenceCurveLengthBoundStatement` (row-level, generic in the slice
  convergence), **proved** here (`sliceConvergenceCurveLengthBound`): curves inside a compact
  set with a `g`-speed bound have chart images of uniformly bounded row length;
* (iii) the endpoint transfer, **proved** here (`centredLimitPointsConverge_chart_of_tendsto`):
  if `xₙ → x` in `N` and the chart images of `x` converge within `C`, so do the chart images of
  `xₙ` (`SliceConvergence.eventually_edist_chart_lt_of_tendsto` and
  `PointConvergesWithin.of_tendsto_edist`).

The assembly applies (i) to `Fₙ = Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ)) ∘ Lc₀.chart` (smooth on the chart domains
by `CentredPastRows.smooth`), whose zero set is the row fiber through `pᵢ` since `det Bᵢ ≠ 0`
(`CentredPastRows.det`), and `pᵢ` lies in the fiber `{yᵢ(zᵢ) = (z.first, z.second)}`
(`CentredPastRows.fiber`). The tail `κ''' n = n + N₀` drops the finitely many rows where the
eventual clauses fail.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, an all-`φ`/all-`Δ` hypothesis, or a sibling
statement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child (i): the uniform implicit-function lift of a curve, generic** (Bamler III line 7141,
`Lem_conv_P_star`, read for the lift; Bamler II Theorem 9.31). On a manifold `N` modelled on
`ℝᵈ` with a smooth metric `g`, let `Uₙ` be open sets exhausting the compacts of `N`, and
`Fₙ : Fin k → N → ℝ` smooth on `Uₙ`, converging in `C^∞` on compacts of every atlas chart to a
smooth `f`. Let `γ : ℝ → N` be smooth with `f(γ t) = 0` and `f` submersive at every `γ t`, and
let `qₙ → γ 0` with eventually `Fₙ(qₙ) = 0`. Then there are a compact `K`, a bound `V` and
curves `σₙ` with `σₙ 1 → γ 1` and, eventually: `σₙ` smooth on `ℝ`, `σₙ(ℝ) ⊆ K`,
`Fₙ(σₙ t) = 0` for all `t`, `σₙ 0 = qₙ`, and `|σₙ'(t)|²_g ≤ V` on `[0, 1]`.

*Why true (route).* Cover `γ([0, 1])` by finitely many chart boxes and subdivide
`0 = t₀ < … < t_m = 1` with `γ([t_{j-1}, t_j])` inside a compact ball of one chart. In a chart,
`Dfₙ → Df` uniformly near the compact arc and `Df` is onto there, so a right inverse
`Pₙ(x) = Dfₙ(x)ᵀ(Dfₙ(x)Dfₙ(x)ᵀ)⁻¹` is uniformly bounded; the implicit function theorem with
parameters (`HasStrictFDerivAt.implicitFunction`, or a uniform contraction) solves
`Fₙ(β(t) + Pₙ(β(t)) s) = 0` for small `s = sₙ(t)`, smooth in `t`, `sₙ → 0` in `C¹`, where
`β(t) = γ(t) + (start shift)`, the start shift chosen so that the first arc begins at `qₙ`.
Each arc is reparametrized by a smooth step flat at both ends (as in `LevelFlatPath`,
`RegularLevelSmoothPathProof.lean`) and the arcs are concatenated, then extended constantly
outside `[0, 1]`; the speeds are bounded by `m · 3 · sup|β'| + o(1)`; the curves stay in the
union `K` of the closed chart balls; the endpoint is `γ(1) + o(1)`. Size: beyond 400. Next split:
(i-1) the Euclidean uniform lift on one arc (one chart, `C¹` convergence on a compact
neighbourhood, start point given), 250–350; (i-2) the subdivision and concatenation, 250–350.

*Refute verdict (adversarial).* Not vacuous: `N = ℝ⁴`, `Fₙ = f` two coordinates, `γ` a
straight segment in the plane `{f = 0}`, `qₙ = γ 0`; `σₙ = γ` reparametrized. Quantifier order:
`K`, `V` before the eventual index, uniform in `n`; `σ` is one sequence. Junk: the convergence is
asserted on compacts of `c.target` for the composite `Fₙ ∘ c.symm`, which only reads `Fₙ` near
the compact, eventually inside `Uₙ` where `Fₙ` is smooth (so the derivatives in
`MapCInfConvergenceOnCompacts` are genuine). If `k > d` no point is submersive, so `γ` cannot
exist. Without the start condition `Fₙ(qₙ) = 0` the claim `σₙ 0 = qₙ` would be false; without
submersivity along `γ` the level of `Fₙ` may be empty near `γ` (`Fₙ = f + 1/n`, `f = x²`). -/
def ChartwiseFiberPathLiftStatement : Prop :=
  ∀ (d k : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] (g : SmoothRiemannianMetric (𝓡 d) N)
    (U : ℕ → Set N), (∀ n, IsOpen (U n)) →
    (∀ K : Set N, IsCompact K → ∀ᶠ n in atTop, K ⊆ U n) →
    ∀ F : ℕ → Fin k → N → ℝ, (∀ n a, ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (F n a) (U n)) →
    ∀ f : Fin k → N → ℝ, (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) →
    (∀ a, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
      (fun n z => F n a (c.symm z)) (fun z => f a (c.symm z))) →
    ∀ γ : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ → (∀ t a, f a (γ t) = 0) →
      (∀ t, ScalarFamilySubmersiveAt (𝓡 d) f (γ t)) →
    ∀ q : ℕ → N, Tendsto q atTop (𝓝 (γ 0)) → (∀ᶠ n in atTop, ∀ a, F n a (q n) = 0) →
      ∃ K : Set N, IsCompact K ∧ ∃ V : ℝ, ∃ σ : ℕ → ℝ → N,
        Tendsto (fun n => σ n 1) atTop (𝓝 (γ 1)) ∧
        ∀ᶠ n in atTop, ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ (σ n) ∧ (∀ t, σ n t ∈ K) ∧
          (∀ t a, F n a (σ n t) = 0) ∧ σ n 0 = q n ∧
          ∀ t ∈ Icc (0 : ℝ) 1, g.inner (σ n t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (σ n) t 1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (σ n) t 1) ≤ V

/-- **Child (ii): uniform length bound for chart images of slow curves** (Bamler III line 7141,
the length bound of the lifts; Bamler II Theorem 9.31). For a slice convergence `Lc` onto
`(N, g)`, a subsequence `ψ → ∞`, a compact `K ⊆ N` and a bound `V`, there is `ℓ` such that,
eventually in `n`, every smooth curve `σ : ℝ → N` inside `K` with `|σ'|²_g ≤ V` on `[0, 1]`
has chart image `Lc.chart_{ψ n} ∘ σ` of time-`(T + t)` row length `≤ ℓ` on `[0, 1]`.

*Why true (route).* Cover `K` by finitely many closed coordinate balls inside charts. On each,
the `C⁰` part of `metric_converges` bounds the pulled back row coefficients by `Λ|w|²`
(`exists_eventually_bilin_le_of_mapCP`) and the `g`-coefficients from below by `λ|w|²`
(`exists_pos_mul_norm_sq_le_bilinear_of_isCompact`), so eventually
`|d chart (v)|²_row ≤ (Λ/λ) |v|²_g` on `K` (the chain rule `mfderiv (chart ∘ c.symm)`, with
`K ⊆ domain` eventually by `exhausts`). By the chain rule for `chart ∘ σ` the integrand of
`unitCurveLength` is `≤ √(ΛV/λ)` on `[0, 1]`; take `ℓ = √(ΛV/λ)`. Size: 200–300.

*Refute verdict (adversarial).* Not vacuous: static flat rows, `chart` the identity, `ℓ = √V`.
Quantifier order: `ℓ` before the eventual index, uniform over all curves in `K` with the speed
bound. Junk: `σ` is smooth on `ℝ` and inside `K`, eventually inside the open chart domain, so
the chain rule applies at every `t`; only `[0, 1]` is integrated. The claim would fail without
`K` compact (curves escaping to where the convergence is not uniform). -/
def SliceConvergenceCurveLengthBoundStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (t : ℝ) (d : ℕ) (N : Type u)
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (Lc : SliceConvergence X φ t g) (ψ : ℕ → ℕ),
    Tendsto ψ atTop atTop → ∀ K : Set N, IsCompact K → ∀ V : ℝ, ∃ ℓ : ℝ,
      ∀ᶠ n in atTop, ∀ σ : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ σ → (∀ s, σ s ∈ K) →
        (∀ s ∈ Icc (0 : ℝ) 1, g.inner (σ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ s 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ s 1) ≤ V) →
        unitCurveLength ((X (φ (ψ n))).S.base.metric ((X (φ (ψ n))).T + t))
          (Lc.chart (ψ n) ∘ σ) ≤ ENNReal.ofReal ℓ

/-! ## (iii) The endpoint transfer, proved -/

/-- The translated row metric is the row metric at the untranslated time. -/
private theorem flc_shiftMetric_eq {Y : ℝ} (Z : LimitRow.{u} E Y) (s : ℝ) :
    Z.shiftMetric s = Z.S.base.metric (Z.T + s) := by
  change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + s / 1)) = _
  rw [div_one]
  exact SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [scaleMetric_inner, one_mul]

/-- The distance of two points of a slab slice is the row distance at the untranslated time. -/
private theorem flc_slab_edist_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (s : ℝ) (hs : (τ : ℝ) = s) (y z : Z.slabPair.flow.Slice τ) :
    edist y z = riemannianEDistOf (Z.S.base.metric (Z.T + s)) y.val z.val := by
  subst hs
  rw [← flc_shiftMetric_eq]
  rfl

/-- **Endpoint transfer (iii).** For a slice convergence `Lc` at a time `s < 0` and indices
`σ → ∞`: if `xₙ → x` in `N` and the chart images `Lc.chart_{σ n}(x)` converge within `C` to `q`
at the relative time `s`, then so do the chart images `Lc.chart_{σ n}(xₙ)`. -/
theorem centredLimitPointsConverge_chart_of_tendsto [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {s : ℝ} (hs : s < 0) {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (Lc : SliceConvergence Z φ s g) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) {x : N} {xs : ℕ → N} (hxs : Tendsto xs atTop (𝓝 x))
    {q : R.flow.SpaceTime}
    (hc : CentredLimitPointsConverge C σ (fun _ => s) (fun n => Lc.chart (σ n) x) q) :
    CentredLimitPointsConverge C σ (fun _ => s) (fun n => Lc.chart (σ n) (xs n)) q := by
  obtain ⟨ys, hys, hcw⟩ := hc
  have hyneg : ∀ n, ((ys n).time : ℝ) < 0 := fun n => (hys n).1.trans_lt hs
  let zs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime := fun n =>
    (Z (φ (σ n))).slabPointAt (ys n).time (hyneg n) (Lc.chart (σ n) (xs n))
  refine ⟨zs, fun n => ⟨(hys n).1, rfl⟩, ?_⟩
  let Xo : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map σ)).flow.SpaceTime :=
    MetricFlow.SmoothConvergence.extend (P := fun o => limitRowFamily Z φ R (o.map σ)) q ys
  let yo : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map σ)).flow.Slice (Xo o).time :=
    fun o => match o with
    | none => q.point
    | some n => (zs n).point
  have hd : Tendsto (fun n => edist (yo (some n)) (Xo (some n)).point) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    filter_upwards [Lc.eventually_edist_chart_lt_of_tendsto hxs hσ
      (ENNReal.toReal_pos hε.ne' hεt)] with n hn
    have he := flc_slab_edist_eq (Z (φ (σ n))) (ys n).time s (hys n).1 (zs n).point
      (ys n).point
    refine (le_of_eq he).trans ?_
    rw [(hys n).2]
    exact (hn.trans_eq (ENNReal.ofReal_toReal hεt)).le
  have h1 := hcw.of_tendsto_edist (x' := yo) rfl hd
  have hY : (fun o : Option ℕ => (⟨(Xo o).time, yo o⟩ :
      (limitRowFamily Z φ R (o.map σ)).flow.SpaceTime)) =
      MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map σ)) q zs := by
    funext o
    cases o <;> rfl
  exact (pointConvergesWithin_congr hY ∅).1 h1

/-! ## (ii) The length bound, proved -/

/-- A Riemannian metric is nonnegative on the diagonal. -/
private theorem flc_inner_self_nonneg {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (y : N) (v : TangentSpace (𝓡 d) y) :
    0 ≤ g.inner y v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (g.pos y v hv).le

/-- **A local tangent bound for the slice charts.** Every `x ∈ N` has an open neighbourhood `W`
and `Λ > 0` such that, eventually in `i`, `W` lies in the chart domain and
`|d chartᵢ(v)|²_{row} ≤ Λ |v|²_g` on `W` (the `C⁰` part of `metric_converges` in the chart at
`x`, against the positive `g`-coefficients on a closed coordinate ball). -/
theorem SliceConvergence.exists_local_tangent_bound {Y : ℝ} {X : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (Lc : SliceConvergence X φ t g) (x : N) :
    ∃ W : Set N, IsOpen W ∧ x ∈ W ∧ ∃ Λ : ℝ, 0 < Λ ∧ ∀ᶠ i in atTop, ∀ y ∈ W,
      y ∈ Lc.domain i ∧ ∀ v : TangentSpace (𝓡 d) y,
        ((X (φ i)).S.base.metric ((X (φ i)).T + t)).inner (Lc.chart i y)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) y v) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) y v)
          ≤ Λ * g.inner y v v := by
  set e := chartAt (EuclideanSpace ℝ (Fin d)) x with he
  have hea : e ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ x
  obtain ⟨r₀, hr₀, hr₀e⟩ := Metric.isOpen_iff.1 e.open_target (e x) (mem_chart_target _ x)
  set Ke := closedBall (e x) (r₀ / 2) with hKe
  have hKet : Ke ⊆ e.target := (closedBall_subset_ball (half_lt_self hr₀)).trans hr₀e
  have hKec : IsCompact Ke := isCompact_closedBall _ _
  have hcont : ContinuousOn (pullbackMetricCoefficients g e.symm) Ke :=
    (g.contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp)
      e.open_target contMDiffOn_chart_symm).continuousOn.mono hKet
  obtain ⟨Λ, hΛ, hev⟩ := exists_eventually_bilin_le_of_mapCP hKec
    (fun i => pullbackMetricCoefficients ((X (φ i)).S.base.metric ((X (φ i)).T + t))
      (Lc.chart i ∘ e.symm))
    _ hcont (Lc.metric_converges e hea Ke hKet hKec 0)
  obtain ⟨lam, hlam, hlamK⟩ := exists_pos_mul_norm_sq_le_bilinear_of_isCompact hKec _ hcont
    fun u hu v hv => pullbackMetricCoefficients_chartAt_symm_pos g x (hKet hu) hv
  have hKeimg : IsCompact (e.symm '' Ke) :=
    hKec.image_of_continuousOn (e.continuousOn_symm.mono hKet)
  refine ⟨e.source ∩ e ⁻¹' ball (e x) (r₀ / 2), e.isOpen_inter_preimage isOpen_ball,
    ⟨mem_chart_source _ x, mem_ball_self (half_pos hr₀)⟩, Λ / lam, div_pos hΛ hlam, ?_⟩
  filter_upwards [hev, Lc.exhausts _ hKeimg] with i hiΛ hiK y hy
  have hzK : e y ∈ Ke := ball_subset_closedBall hy.2
  have hyz : e.symm (e y) = y := e.left_inv hy.1
  have hyd : y ∈ Lc.domain i := by
    have := hiK ⟨e y, hzK, rfl⟩
    rwa [hyz] at this
  refine ⟨hyd, fun v => ?_⟩
  have hsymm : MDifferentiableAt (𝓡 d) (𝓡 d) e.symm (e y) :=
    mdifferentiableAt_atlas_symm hea (e.map_source hy.1)
  have he' : MDifferentiableAt (𝓡 d) (𝓡 d) e y := mdifferentiableAt_atlas hea hy.1
  have hch : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) y :=
    ((Lc.chart_smooth i).contMDiffAt ((Lc.domain_open i).mem_nhds hyd)).mdifferentiableAt
      (by simp)
  set w : EuclideanSpace ℝ (Fin d) := mfderiv (𝓡 d) (𝓡 d) e y v with hw
  have hcomp : (mfderiv (𝓡 d) (𝓡 d) e.symm (e y)).comp (mfderiv (𝓡 d) (𝓡 d) e y) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 d) y) := by
    rw [← mfderiv_comp y hsymm he']
    have h1 : mfderiv (𝓡 d) (𝓡 d) (id : N → N) y = ContinuousLinearMap.id _ _ := mfderiv_id
    rw [← h1]
    exact Filter.EventuallyEq.mfderiv_eq (e.eventually_left_inverse hy.1)
  have hid : mfderiv (𝓡 d) (𝓡 d) e.symm (e y) w = v := DFunLike.congr_fun hcomp v
  have hchy : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) (e.symm (e y)) := by
    rwa [hyz]
  have hrow : pullbackMetricCoefficients ((X (φ i)).S.base.metric ((X (φ i)).T + t))
      (Lc.chart i ∘ e.symm) (e y) w w =
      ((X (φ i)).S.base.metric ((X (φ i)).T + t)).inner (Lc.chart i y)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) y v)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) y v) := by
    rw [pullbackMetricCoefficients_apply, mfderiv_comp_apply (e y) hchy hsymm, hid]
    have key : ∀ y' : N, y' = y →
        ((X (φ i)).S.base.metric ((X (φ i)).T + t)).inner (Lc.chart i y')
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) y' v)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) y' v) =
        ((X (φ i)).S.base.metric ((X (φ i)).T + t)).inner (Lc.chart i y)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) y v)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) y v) := by
      rintro _ rfl
      rfl
    exact key _ hyz
  have hg : pullbackMetricCoefficients g e.symm (e y) w w = g.inner y v v := by
    rw [pullbackMetricCoefficients_apply, hid]
    have key : ∀ y' : N, y' = y → g.inner y' v v = g.inner y v v := by
      rintro _ rfl
      rfl
    exact key _ hyz
  have h1 : pullbackMetricCoefficients ((X (φ i)).S.base.metric ((X (φ i)).T + t))
      (Lc.chart i ∘ e.symm) (e y) w w ≤ Λ * ‖w‖ ^ 2 := hiΛ (e y) hzK w
  have h2 : lam * ‖w‖ ^ 2 ≤ pullbackMetricCoefficients g e.symm (e y) w w := hlamK (e y) hzK w
  rw [hrow] at h1
  rw [hg] at h2
  calc _ ≤ Λ * ‖w‖ ^ 2 := h1
    _ = Λ / lam * (lam * ‖w‖ ^ 2) := by field_simp
    _ ≤ Λ / lam * g.inner y v v := mul_le_mul_of_nonneg_left h2 (div_pos hΛ hlam).le

/-- **Child (ii), proved** (`SliceConvergenceCurveLengthBoundStatement`): cover `K` by finitely
many neighbourhoods of `SliceConvergence.exists_local_tangent_bound`, take `Λ` the sum of their
constants, and bound the integrand of `unitCurveLength` by `√(ΛV)` via the chain rule. -/
theorem sliceConvergenceCurveLengthBound : SliceConvergenceCurveLengthBoundStatement.{u} E := by
  intro Y X φ t d N _ _ _ g Lc ψ hψ K hK V
  choose W hWo hxW Λ hΛ hev using fun x : N => Lc.exists_local_tangent_bound x
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hWo fun x _ => mem_iUnion.2 ⟨x, hxW x⟩
  set Λm := ∑ x ∈ s, Λ x with hΛm
  have hΛm0 : 0 ≤ Λm := Finset.sum_nonneg fun x _ => (hΛ x).le
  refine ⟨Real.sqrt (Λm * V), ?_⟩
  have hall : ∀ᶠ i in atTop, ∀ x ∈ s, ∀ y ∈ W x, y ∈ Lc.domain i ∧
      ∀ v : TangentSpace (𝓡 d) y,
        ((X (φ i)).S.base.metric ((X (φ i)).T + t)).inner (Lc.chart i y)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) y v) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart i) y v)
          ≤ Λ x * g.inner y v v :=
    (Filter.eventually_all_finset s).2 fun x _ => hev x
  filter_upwards [hψ.eventually hall] with n hn σ hσ hσK hV
  have hKb : ∀ y ∈ K, y ∈ Lc.domain (ψ n) ∧ ∀ v : TangentSpace (𝓡 d) y,
      ((X (φ (ψ n))).S.base.metric ((X (φ (ψ n))).T + t)).inner (Lc.chart (ψ n) y)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart (ψ n)) y v)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Lc.chart (ψ n)) y v) ≤ Λm * g.inner y v v := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hs hy)
    obtain ⟨hyd, hb⟩ := hn x hx y hyx
    refine ⟨hyd, fun v => (hb v).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => (hΛ j).le) hx)
      (flc_inner_self_nonneg g y v)
  unfold unitCurveLength
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (Real.sqrt (Λm * V)))
    measurableSet_Icc fun s' hs' => ?_).trans ?_
  · obtain ⟨hyd, hb⟩ := hKb (σ s') (hσK s')
    have hch : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) (Lc.chart (ψ n)) (σ s') :=
      ((Lc.chart_smooth _).contMDiffAt ((Lc.domain_open _).mem_nhds hyd)).mdifferentiableAt
        (by simp)
    have hσd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) σ s' :=
      hσ.contMDiffAt.mdifferentiableAt (by simp)
    rw [mfderiv_comp_apply s' hch hσd]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    calc _ ≤ Λm * g.inner (σ s') (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ s' 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ s' 1) := hb _
      _ ≤ Λm * V := mul_le_mul_of_nonneg_left (hV s' hs') hΛm0
  · rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

/-! ## The fiber identification -/

/-- **An invertible matrix detects the fiber.** If `∑ⱼ Bₐⱼ (yⱼ(t, x) - yⱼ(t, p)) = 0` for all
`a` and `det B ≠ 0`, then `yⱼ(t, x) = yⱼ(t, p)` for all `j`. -/
theorem fiberLiftCore_eq_of_coords {M : Type*} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (y : Fin 2 → ℝ → M → ℝ) (t : ℝ) (p x : M)
    (h0 : ∀ a, ∑ j, B a j * (y j t x - y j t p) = 0) (j : Fin 2) : y j t x = y j t p := by
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hB
    (v := fun j => y j t x - y j t p) (funext fun a => by
      simpa [Matrix.mulVec, dotProduct] using h0 a)
  have := congrFun hv j
  simp only [Pi.zero_apply] at this
  linarith

/-! ## The assembly -/

/-- **Child (c-ii) of 7a-4(i) (`CentredLimitFiberLiftCoreStatement`) over its children.** See
the module docstring. -/
theorem centredLimitFiberLiftCore_of_children
    (hlift : ChartwiseFiberPathLiftStatement.{u})
    (hlen : SliceConvergenceCurveLengthBoundStatement.{u} E) :
    CentredLimitFiberLiftCoreStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' c hc hint hcd Lc₀ hreach κ'' hκ'' Ψ₀ hL γ hγ hγz hγs qt hqt hcapt
  set ψ : ℕ → ℕ := (κ ∘ κ') ∘ κ'' with hψdef
  have hψ : StrictMono ψ := (hκ.comp hκ').comp hκ''
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hT : ∀ i, (h.limitRow Y hent i).T + -1 / 2 = (z i).time := fun i => by
    change (z i).time + 1 / 2 + -1 / 2 = _
    ring
  -- the row coordinates at time `zᵢ` are smooth
  have hyz : ∀ i j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i j (z i).time) := by
    intro i j
    have hmem : (z i).time ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) :=
      ⟨by linarith [h.start_add i], by linarith⟩
    exact (h.smooth i j).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      fun x => ⟨hmem, mem_univ _⟩
  have hG : ∀ i a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : (X i).data.M =>
      centredPoleCoords B y (fun i => (z i).time) p i a ((h.limitRow Y hent i).T + -1 / 2)
        x) := by
    intro i a
    rw [hT i]
    simp only [centredPoleCoords, splittingLinearAction, poleShiftedCoordinates,
      Fin.sum_univ_two]
    exact (contMDiff_const.mul ((hyz i 0).sub contMDiff_const)).add
      (contMDiff_const.mul ((hyz i 1).sub contMDiff_const))
  -- the pulled back coordinates
  let F : ℕ → Fin 2 → c.Carrier → ℝ := fun n a x =>
    centredPoleCoords B y (fun i => (z i).time) p (φ (ψ n)) a
      ((h.limitRow Y hent (φ (ψ n))).T + -1 / 2) (Lc₀.chart (ψ n) x)
  have hFsm : ∀ n a, ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (F n a) (Lc₀.domain (ψ n)) :=
    fun n a => (hG (φ (ψ n)) a).comp_contMDiffOn (Lc₀.chart_smooth (ψ n))
  have hcap' := hκ''.tendsto_atTop.eventually hcapt
  have hq0 : ∀ᶠ n in atTop, ∀ a, F n a (qt (κ'' n)) = 0 := by
    filter_upwards [hcap'] with n hn a
    have he : Lc₀.chart (ψ n) (qt (κ'' n)) = p (φ (ψ n)) := hn.2
    simp only [F, he, hT, centredPoleCoords, splittingLinearAction, poleShiftedCoordinates,
      sub_self, mul_zero, Finset.sum_const_zero]
  obtain ⟨K, hK, V, σ, hσ1, hσev⟩ := hlift c.dim 2 c.Carrier (c.metric (-1 / 2))
    (fun n => Lc₀.domain (ψ n)) (fun n => Lc₀.domain_open _)
    (fun K hK => hψt.eventually (Lc₀.exhausts K hK)) F hFsm Ψ₀ hL.1 (fun a c' hc' => hL.2 a c' hc')
    γ hγ hγz hγs (fun n => qt (κ'' n)) (hqt.comp hκ''.tendsto_atTop) hq0
  obtain ⟨ℓ, hℓ⟩ := hlen Y (h.limitRow Y hent) φ (-1 / 2) c.dim c.Carrier (c.metric (-1 / 2))
    Lc₀ ψ hψt K hK V
  have hexh := hψt.eventually (Lc₀.exhausts K hK)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hσev.and (hℓ.and (hcap'.and hexh)))
  have hpf : ∀ i, y i 0 (z i).time (p i) = (z i).first ∧
      y i 1 (z i).time (p i) = (z i).second := by
    intro i
    obtain ⟨q, hq, -⟩ := h.fiber i
    rw [← hq]
    exact ⟨q.1.2, q.2⟩
  refine ⟨ℓ, fun n => n + N₀, fun a b hab => by simpa using hab,
    fun n => Lc₀.chart (ψ (n + N₀)) ∘ σ (n + N₀), fun n => ?_, fun n t => ?_, fun n => ?_,
    fun n => ?_, ?_⟩
  · obtain ⟨⟨hsm, hK', -⟩, -, -, hKd⟩ := hN₀ (n + N₀) (Nat.le_add_left _ _)
    exact (Lc₀.chart_smooth (ψ (n + N₀))).comp_contMDiff hsm fun t => hKd (hK' t)
  · obtain ⟨⟨-, -, hF, -⟩, -⟩ := hN₀ (n + N₀) (Nat.le_add_left _ _)
    have h0 : ∀ a, ∑ j, B (φ (ψ (n + N₀))) a j *
        (y (φ (ψ (n + N₀))) j (z (φ (ψ (n + N₀)))).time
          (Lc₀.chart (ψ (n + N₀)) (σ (n + N₀) t)) -
          y (φ (ψ (n + N₀))) j (z (φ (ψ (n + N₀)))).time (p (φ (ψ (n + N₀))))) = 0 := by
      intro a
      have := hF t a
      simp only [F, hT, centredPoleCoords, splittingLinearAction, poleShiftedCoordinates]
        at this
      exact this
    have hj := fiberLiftCore_eq_of_coords _ (h.det _) _ _ _ _ h0
    obtain ⟨hp0, hp1⟩ := hpf (φ (ψ (n + N₀)))
    exact ⟨(hj 0).trans hp0, (hj 1).trans hp1⟩
  · obtain ⟨⟨-, -, -, h0, -⟩, -, hcap, -⟩ := hN₀ (n + N₀) (Nat.le_add_left _ _)
    change Lc₀.chart (ψ (n + N₀)) (σ (n + N₀) 0) = _
    rw [h0]
    exact hcap.2
  · obtain ⟨⟨hsm, hK', -, -, hV⟩, hl, -⟩ := hN₀ (n + N₀) (Nat.le_add_left _ _)
    have := hl (σ (n + N₀)) hsm hK' hV
    rw [hT] at this
    exact this
  · have hν : StrictMono (κ'' ∘ fun n => n + N₀) :=
      hκ''.comp fun a b hab => by simpa using hab
    have h1 := centredLimitPointsConverge_comp_sliceId (hreach (γ 1)) hν
    have h2 := centredLimitPointsConverge_chart_of_tendsto (by norm_num : (-1 / 2 : ℝ) < 0) Lc₀
      ((hκ.comp hκ').comp hν).tendsto_atTop (hσ1.comp (tendsto_add_atTop_nat N₀)) h1
    exact h2

/-- **Child (c-ii) of 7a-4(i) over the generic lift alone**: child (ii) is proved
(`sliceConvergenceCurveLengthBound`). -/
theorem centredLimitFiberLiftCore_of_lift (hlift : ChartwiseFiberPathLiftStatement.{u}) :
    CentredLimitFiberLiftCoreStatement.{u} E :=
  centredLimitFiberLiftCore_of_children hlift sliceConvergenceCurveLengthBound

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitTwoSidedStatic
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds

/-!
# The strong base-time stage of the pointed limit `P′` in the proof of Theorem 9.24

Bamler, *Compactness theory of the space of super Ricci flows*, proof of Theorem 9.24 (TeX
l.6240–6242), takes a Hamilton-side pointed limit `P′` of incomplete Ricci flows. Following scout
S-PP, one two-sided stage of `P′` starts with a static extraction at the **base time**. The static
stage `exists_baseTime_stage` (module `LocalFlowLimitTwoSidedStatic`) gives convergence of the
pulled-back base-time metrics `G k` to the limit metric only on compact subsets of the relatively
compact open set `V`. That does not control `G k` near `closure V \ V`, and the forward and backward
extraction needs such control (review R-B1A1, finding F1). This file proves the **strong stage**:
the same hypotheses and conclusion, plus the uniform two-sided bound

`(S)` for every `ε > 0`, eventually `(1 - ε) gQ ≤ G k ≤ (1 + ε) gQ` on all of `V`.

It is not Hamilton's compactness theorem as printed.

DifferentialGeometry's static engine
`CheegerGromovCompactness.exists_finite_pointed_metric_convergence_of_compact_balls` does not state
`(S)`: its proof runs DifferentialGeometry's public comparison engine
`CheegerGromovCompactness.exists_finite_pointed_metric_comparison_of_local_curvature_injectivity`,
which gives convergence on compact subsets of an open `U ⊇ closure V`, and then drops `U`. Here
that route is followed with `U` kept: local completion of the base balls
(`Geometry.exists_complete_metric_extension_of_riemannianClosedBall`), local injectivity
(`PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.local_metric_injectivity`,
`CheegerGromovCompactness.hasInjRadiusAt_of_expMap_injOn`), the comparison engine, and `(S)` from
`MetricCInfConvergenceOnCompacts.eventually_quadratic_bounds` on the compact set `closure V ⊆ U`.

## Main results

- `eventually_quadratic_bounds_restrictOpenOfSubset`: convergence on compact subsets of an open
  `U ⊇ closure V`, with `closure V` compact, gives `(S)` on `V` for the restricted metrics.
- `exists_finite_pointed_metric_convergence_of_compact_balls_uniform`: adapted from
  DifferentialGeometry's static engine, for compact closed balls of radius `R₀` at every index,
  with `(S)` added to its conclusion.
- `exists_baseTime_stage_uniform`: **the strong static stage.** The hypotheses and conclusion of
  `exists_baseTime_stage`, plus `(S)`.
- `exists_baseTime_stage_uniform_of_totalVolume`: the same under the hypotheses of the S-PP probe.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): the proof of
`exists_finite_pointed_metric_convergence_of_compact_balls_uniform` follows, almost step for step,
the arguments of the public `exists_finite_pointed_metric_convergence_of_local_metric_agreement` and
of the private `exists_uniform_injectivity_of_complete_metric_extension` and
`exists_finite_pointed_metric_convergence_of_all_compact_balls`, in
`Geometry/Compactness/CheegerGromov/Pointed/Compactness/LocalMetricExtension.lean` (namespace
`DifferentialGeometry.CheegerGromovCompactness`). Changes: the open set `U ⊇ closure V` is kept and
the uniform two-sided bound `(S)` on `V` is added to the conclusion; the private steps are inlined;
the model is specialised to `𝓘(ℝ, E)` with `E : Type`; compactness of the closed `R₀`-balls is
assumed at every index, so DifferentialGeometry's initial shift of the sequence is removed; this
repository's `curvDerivNormSq_le_sq` is used. Only public DifferentialGeometry declarations are
called. DifferentialGeometry is Copyright 2026 The DifferentialGeometry contributors.

The lemma `eventually_quadratic_bounds_restrictOpenOfSubset` is lifted from reviewer R-B1A1's
compiled scratch lemma `RB1A1Diag.uniform_on_V_of_openSet`.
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform two-sided bounds on `V` from convergence on an open `U ⊇ closure V`** (lifted from
reviewer R-B1A1's scratch lemma `RB1A1Diag.uniform_on_V_of_openSet`). If metrics `GU k` on an open
`U` converge to `gQ` in `C^∞` on compact subsets of `U`, and `closure V ⊆ U` is compact, then for
every `ε > 0`, eventually `(1 - ε) gQ ≤ GU k ≤ (1 + ε) gQ` on all of `V`. This is
DifferentialGeometry's `MetricCInfConvergenceOnCompacts.eventually_quadratic_bounds` on the compact
preimage of `closure V` in `U`. -/
theorem eventually_quadratic_bounds_restrictOpenOfSubset {Q : Type} [TopologicalSpace Q]
    [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
    (gQ : SmoothRiemannianMetric 𝓘(ℝ, E) Q) {V U : Opens Q} (hV : IsCompact (closure (V : Set Q)))
    (hVU : closure (V : Set Q) ⊆ U) {GU : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) U}
    (hconv : MetricCInfConvergenceOnCompacts GU (gQ.restrictOpen U) (gQ.restrictOpen U)) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ (x : V) (v : TangentSpace 𝓘(ℝ, E) x),
      (1 - ε) * (gQ.restrictOpen V).inner x v v ≤
        ((GU k).restrictOpenOfSubset (subset_closure.trans hVU : V ≤ U)).inner x v v ∧
      ((GU k).restrictOpenOfSubset (subset_closure.trans hVU : V ≤ U)).inner x v v ≤
        (1 + ε) * (gQ.restrictOpen V).inner x v v := by
  intro ε hε
  have hK : IsCompact (((↑) : U → Q) ⁻¹' closure (V : Set Q)) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (fun z hz => ⟨⟨z, hVU hz⟩, rfl⟩)).mpr hV
  filter_upwards [hconv.eventually_quadratic_bounds hK hε] with k hk x v
  exact hk ⟨x, hVU (subset_closure x.2)⟩ (subset_closure x.2) v

/-- **Adapted from DifferentialGeometry's static Cheeger–Gromov engine, with uniform bounds on
`V`.** Let `X` be a pointed sequence of connected Riemannian manifolds modelled on `E` (`dim E ≥ 1`)
whose closed balls of radius `R₀` about the base points are compact, with bounds on all derivatives
of the curvature on the closed `R`-balls, `|Rm| ≤ C₀` there, and `vol B(x, a) ≥ κ aⁿ` for every `x`
in the closed `r`-ball, where `0 ≤ r < R < R₀`, `r + a ≤ R` and `a⁴ C₀² ≤ 1`. Then the conclusion of
DifferentialGeometry's static engine
`CheegerGromovCompactness.exists_finite_pointed_metric_convergence_of_compact_balls` holds, and in
addition the pulled-back metrics `G k` satisfy, for every `ε > 0`, eventually
`(1 - ε) gQ ≤ G k ≤ (1 + ε) gQ` on all of `V`.

The proof follows DifferentialGeometry's own route (see the module docstring for the attribution):
each closed `R₀`-ball gets a complete metric agreeing with the given one near it
(`Geometry.exists_complete_metric_extension_of_riemannianClosedBall`), the curvature and the
injectivity radius (`FiniteHorn.local_metric_injectivity`, `hasInjRadiusAt_of_expMap_injOn`) are
transferred to it, the public comparison engine
`CheegerGromovCompactness.exists_finite_pointed_metric_comparison_of_local_curvature_injectivity`
is run on the completed metrics, and its open set `U ⊇ closure V` is kept for
`eventually_quadratic_bounds_restrictOpenOfSubset`. -/
theorem exists_finite_pointed_metric_convergence_of_compact_balls_uniform
    [NeZero (Module.finrank ℝ E)] (X : PointedRiemannianSeq.{u} (I := 𝓘(ℝ, E)))
    (hconn : ∀ k, ConnectedSpace (X.obj k).M) {R₀ R r a κ C₀ : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hRR₀ : R < R₀) (ha : 0 < a) (hra : r + a ≤ R) (hκ : 0 < κ) (hac : a ^ 4 * C₀ ^ 2 ≤ 1)
    (hcompact : ∀ k,
      IsCompact (riemannianClosedBallOf (X.obj k).metric (X.obj k).basepoint R₀))
    (hjets : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (X.obj k) (X.obj k).basepoint R p C)
    (hcurv : ∀ᶠ k in atTop, HasLocalCurvDerivBound (X.obj k) (X.obj k).basepoint R 0 C₀)
    (hvol : ∀ᶠ k in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj k).metric (X.obj k).basepoint r,
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤ riemannianVolumeMeasure 𝓘(ℝ, E) (X.obj k).M
        (X.obj k).metric (riemannianBallOf (X.obj k).metric x a)) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∃ Q : Type, ∃ top : TopologicalSpace Q, letI := top
      ∃ charts : ChartedSpace E Q, letI := charts
      ∃ hman : IsManifold 𝓘(ℝ, E) ∞ Q, letI := hman
      ∃ hT2 : T2Space Q, letI := hT2
      ∃ hsc : SecondCountableTopology Q, letI := hsc
      ∃ (gQ : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (V : Opens Q) (q : Q)
        (Φ : ∀ k, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q (X.obj (phi k)).M ∞)
        (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) V),
        IsCompact (closure (V : Set Q)) ∧ q ∈ V ∧
        (∀ k, closure (V : Set Q) ⊆ (Φ k).source) ∧
        (∀ k, Φ k q = (X.obj (phi k)).basepoint) ∧
        (∀ k, riemannianClosedBallOf (X.obj (phi k)).metric (X.obj (phi k)).basepoint r ⊆
          Φ k '' (V : Set Q)) ∧
        (∀ k, Φ k '' closure (V : Set Q) ⊆
          riemannianBallOf (X.obj (phi k)).metric (X.obj (phi k)).basepoint R) ∧
        (∀ k (x : V) (v w : TangentSpace 𝓘(ℝ, E) x), (G k).inner x v w =
          (X.obj (phi k)).metric.inner (Φ k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) w)) ∧
        MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) ∧
        ∀ ε > 0, ∀ᶠ k in atTop, ∀ (x : V) (v : TangentSpace 𝓘(ℝ, E) x),
          (1 - ε) * (gQ.restrictOpen V).inner x v v ≤ (G k).inner x v v ∧
          (G k).inner x v v ≤ (1 + ε) * (gQ.restrictOpen V).inner x v v := by
  -- complete metrics `g' k` that agree with `X.obj k` on an open `U' k ⊇ B̄(p_k, R₀)`
  choose g' U' hcomplete hU' hKU' hsame hle _ hopen hclosed _ using fun k =>
    Geometry.exists_complete_metric_extension_of_riemannianClosedBall (X.obj k).metric
      (X.obj k).basepoint (hcompact k)
  let Y : PointedRiemannianSeq.{u} (I := 𝓘(ℝ, E)) := ⟨fun k => { X.obj k with metric := g' k }⟩
  have hcompleteY : SeqMetricComplete Y := ⟨fun k => (hcomplete k).complete⟩
  have hRU : ∀ k, ∀ z ∈ riemannianClosedBallOf (X.obj k).metric (X.obj k).basepoint R,
      z ∈ U' k := fun k z hz => hKU' k (riemannianClosedBallOf_mono _ _ hRR₀.le hz)
  have hgerm : ∀ k, ∀ z ∈ U' k, ∀ᶠ w in 𝓝 z, ∀ v v' : TangentSpace 𝓘(ℝ, E) w,
      (g' k).inner w v v' = (X.obj k).metric.inner w v v' := fun k z hz => by
    filter_upwards [(hU' k).mem_nhds hz] with w hw v v'
    rw [hsame k w hw]
  -- the curvature bounds hold for `Y`
  have hjetsY : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (Y.obj k) (Y.obj k).basepoint R p C := by
    intro p
    obtain ⟨C, hC, hb⟩ := hjets p
    refine ⟨C, hC, hb.mono fun k hk x hx => ?_⟩
    change x ∈ riemannianClosedBallOf (g' k) (X.obj k).basepoint R at hx
    rw [hclosed k R (hr.trans hrR.le) hRR₀] at hx
    change curvDerivNorm p (g' k) x ≤ C
    rw [curvDerivNorm_eq_of_metric_eventuallyEq _ _ x (hgerm k x (hRU k x hx)) p]
    exact hk x hx
  -- a uniform injectivity radius for `Y` on the closed `r`-balls
  obtain ⟨iota, hiota, hinj⟩ :=
    PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.local_metric_injectivity.{u}
      (I := 𝓘(ℝ, E)) hκ
  have hinjY : ∀ᶠ k in atTop, ∀ x : (Y.obj k).M,
      riemannianEDistOf (Y.obj k).metric (Y.obj k).basepoint x ≤ ENNReal.ofReal r →
        HasInjRadiusAt (Y.obj k) x (iota * a) := by
    filter_upwards [hcurv, hvol] with k hk hv x hx
    change x ∈ riemannianClosedBallOf (g' k) (X.obj k).basepoint r at hx
    rw [hclosed k r hr (hrR.trans hRR₀)] at hx
    have heq : ∀ z ∈ riemannianClosedBallOf (X.obj k).metric (X.obj k).basepoint R,
        (g' k).inner z = (X.obj k).metric.inner z := fun z hz => hsame k z (hRU k z hz)
    refine hasInjRadiusAt_of_expMap_injOn (Y.obj k) x (mul_pos hiota ha)
      (hinj (X.obj k).M (g' k) (hcomplete k) x a ha (fun y hy => ?_) ?_)
    · rw [riemannianBallOf_eq_of_eqOn_outer_closedBall _ _ hr ha.le hra hx heq (hle k)] at hy
      have hyR := riemannianClosedBallOf_subset_of_add_radius_le _ hr ha.le hra hx
        (show riemannianEDistOf (X.obj k).metric x y ≤ ENNReal.ofReal a from le_of_lt hy)
      have hRm : curvDerivNorm 0 (g' k) y ≤ C₀ := by
        rw [curvDerivNorm_eq_of_metric_eventuallyEq _ _ y (hgerm k y (hRU k y hyR)) 0]
        exact hk y hyR
      exact (mul_le_mul_of_nonneg_left (curvDerivNormSq_le_sq hRm) (by positivity)).trans hac
    · rw [Geometry.Measure.riemannianVolumeMeasure_ball_eq_of_eqOn_outer_closedBall _ _ hr ha.le
        hra hx heq (hle k)]
      exact hv x hx
  -- the public comparison engine on `Y`
  obtain ⟨phi, hphi, Q, top, charts, hman, hT2, hsc, gQ, V, W, q, F, GW, hV, hVW, hq, hG, hconv,
      hPhi⟩ :=
    exists_finite_pointed_metric_comparison_of_local_curvature_injectivity Y hcompleteY hconn hr
      hrR (mul_pos hiota ha) hjetsY hinjY
  let := top
  let := charts
  let := hman
  let := hT2
  let := hsc
  have : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace E Q
  have : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  have : SigmaCompactSpace W := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hVW' : V ≤ W := subset_closure.trans hVW
  -- shift past the index where the partial diffeomorphisms exist, and choose them
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hPhi.and hG)
  have hshift : StrictMono fun k : ℕ => k + N := fun _ _ h => Nat.add_lt_add_right h N
  choose Ψ hsource hEq hbase hcapture himage using
    fun k => (hN (k + N) (Nat.le_add_left N k)).1
  -- the balls of the completed metrics are those of `X.obj k` (local completion)
  have hupper : ∀ k, Ψ k '' closure (V : Set Q) ⊆
      riemannianBallOf (X.obj (phi (k + N))).metric (X.obj (phi (k + N))).basepoint R :=
    fun k z hz => (Set.ext_iff.mp (hopen (phi (k + N)) R hRR₀.le) z).mp (himage k hz)
  refine ⟨fun k => phi (k + N), hphi.comp hshift, Q, top, charts, hman, hT2, hsc, gQ, V, q, Ψ,
    fun k => (GW (k + N)).restrictOpenOfSubset hVW', hV, hq,
    fun k => hVW.trans (subset_closure.trans (hsource k)), hbase,
    fun k z hz => hcapture k z
      ((Set.ext_iff.mp (hclosed (phi (k + N)) r hr (hrR.trans hRR₀)) z).mpr hz),
    hupper, fun k x v w => ?_, ?_,
    eventually_quadratic_bounds_restrictOpenOfSubset gQ hV hVW (hconv.comp_subseq hshift)⟩
  · -- the pull-back identity: `Ψ k = F (k + N)` near `x`, and `g' = g` at `Ψ k x`
    have hx : (x : Q) ∈ (Ψ k).source := hsource k (subset_closure (hVW' x.2))
    have hnear : (Ψ k : Q → (X.obj (phi (k + N))).M) =ᶠ[𝓝 (x : Q)] F (k + N) :=
      eventuallyEq_of_mem ((Ψ k).open_source.mem_nhds hx) (hEq k)
    have hxU : Ψ k x ∈ U' (phi (k + N)) := hRU _ _
      (show riemannianEDistOf (X.obj (phi (k + N))).metric (X.obj (phi (k + N))).basepoint
        (Ψ k x) ≤ ENNReal.ofReal R from le_of_lt (hupper k ⟨x, subset_closure x.2, rfl⟩))
    change (GW (k + N)).inner ⟨x, hVW' x.2⟩ v w = _
    rw [← hsame _ _ hxU, hnear.self_of_nhds, hnear.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))]
    exact (hN (k + N) (Nat.le_add_left N k)).2 ⟨x, hVW' x.2⟩ v w
  · have he : (gQ.restrictOpen W).restrictOpenOfSubset hVW' = gQ.restrictOpen V :=
      SmoothRiemannianMetric.ext_inner fun _ _ _ => rfl
    have hc := (hconv.comp_subseq hshift).restrictOpenOfSubset hVW'
    rw [he] at hc
    exact hc

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

/-- **The strong static base-time stage of `P′`** (proof of Bamler's Theorem 9.24, TeX
l.6240–6242, in the one-stage form of scout S-PP, with the uniform bound `(S)` that review R-B1A1
F1 requires). The hypotheses and the conclusion are those of `exists_baseTime_stage`: smooth Ricci
flows `g i` on `[-τ, 0]` with base balls `B_{g_i(0)}(y_i, D')`, `D' < D`, relatively compact,
`|Rm| ≤ C` on `B_{g_i(0)}(y_i, D)` over `[-τ, 0]`, `vol B_{g_i(0)}(y_i, D) ≥ c > 0`, and
`0 ≤ r < R < D`; a subsequence, a limit manifold `Q`, a relatively compact open `V ∋ q`, partial
diffeomorphisms `Φ k` into the connected components of the base points capturing the closed
`r`-ball and sending `closure V` into the open `R`-ball, and the pull-backs `G k` of the base-time
metrics converging to `gQ` in `C^∞` on compact subsets of `V`. In addition, the last conjunct
`(S)`: for every `ε > 0`, eventually `(1 - ε) gQ ≤ G k ≤ (1 + ε) gQ` on all of `V`.

The hypotheses of the engine are derived at the base time as in `exists_baseTime_stage`
(`curvDerivNorm_le_shiJetConst`, `ofReal_chainVolumeConst_le_volume_ball`,
`isCompact_riemannianClosedBallOf_of_lt`); the engine is
`exists_finite_pointed_metric_convergence_of_compact_balls_uniform`, run on the connected
components of the base points. There is no loss of radius. It is not Hamilton's compactness
theorem as printed. -/
theorem exists_baseTime_stage_uniform [NeZero (Module.finrank ℝ E)]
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
        MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) ∧
        ∀ ε > 0, ∀ᶠ k in atTop, ∀ (x : V) (v : TangentSpace 𝓘(ℝ, E) x),
          (1 - ε) * (gQ.restrictOpen V).inner x v v ≤ (G k).inner x v v ∧
          (G k).inner x v v ≤ (1 + ε) * (gQ.restrictOpen V).inner x v v := by
  set n := Module.finrank ℝ E with hn
  set Cp := max C 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have hCCp : C ≤ Cp := le_max_left _ _
  have hD : 0 < D := by linarith
  -- the scale of the engine and of the volume chain (as in `exists_baseTime_stage`)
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
  set N := ⌊r / ε⌋₊ with hN
  have hrN : r < (N + 1) * ε := by
    have := Nat.lt_floor_add_one (r / ε)
    rwa [div_lt_iff₀ hε0] at this
  have hND : (N + 4) * ε < D := by
    have h1 : (N : ℝ) ≤ r / ε := Nat.floor_le (div_nonneg hr hε0.le)
    have h2 : (N : ℝ) * ε ≤ r := by rwa [le_div_iff₀ hε0] at h1
    nlinarith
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
  have hcompact : ∀ i,
      IsCompact (riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint ((R + D) / 2)) :=
    fun i => (X0.obj i).isCompact_closedBall_connectedComponent _
      (isCompact_riemannianClosedBallOf_of_lt (g i 0) (y i) (hcpt i) (by linarith) (by linarith))
  have hjets : ∀ p : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ i in atTop,
      HasLocalCurvDerivBound (X.obj i) (X.obj i).basepoint R p C' := by
    intro p
    refine ⟨max (shiJetConst n p (max C 1) τ ((D - R) / 2)) 0, le_max_right _ _,
      Eventually.of_forall fun i => HasLocalCurvDerivBound.connectedComponent ?_⟩
    intro x hx
    change riemannianEDistOf (g i 0) (y i) x ≤ ENNReal.ofReal R at hx
    change curvDerivNorm p (g i 0) x ≤ _
    have hsub : riemannianClosedBallOf (g i 0) x ((D - R) / 2) ⊆
        riemannianClosedBallOf (g i 0) (y i) (R + (D - R) / 2) :=
      riemannianClosedBallOf_subset_of_add_radius_le _ (by linarith) (by linarith) le_rfl hx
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
  have hcurv : ∀ᶠ i in atTop, HasLocalCurvDerivBound (X.obj i) (X.obj i).basepoint R 0 Cp :=
    Eventually.of_forall fun i => HasLocalCurvDerivBound.connectedComponent fun x hx =>
      (hRm i 0 ⟨by linarith, le_rfl⟩ x
        (lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff hD).2 hRD))).trans hCCp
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
      hcapture, himage, hmetric, hconv, hS⟩ :=
    exists_finite_pointed_metric_convergence_of_compact_balls_uniform X hconn hr hrR
      (show R < (R + D) / 2 by linarith) hε0 (by linarith : r + ε ≤ R) hκ0 hac hcompact hjets
      hcurv hvolX
  let := top
  let := charts
  let := hman
  let := hT2
  let := hsc
  refine ⟨phi, hphi, Q, top, charts, hman, hT2, hsc, gQ, V, q, Φ, G, hV, hq, hsource,
    fun k => congrArg Subtype.val (hbase k), fun k z hz => ?_, fun k => ?_, hmetric, hconv, hS⟩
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

/-- **The strong static base-time stage under the hypotheses of the S-PP probe**: smooth Ricci
flows on `(-Tm, Tp)` with `Tm, Tp > 0`, every point within `g_i(0)`-distance `D` of `y_i`,
relatively compact balls of every radius `< D`, `|Rm| ≤ C` everywhere on the window, and total
volume `≥ c > 0`. These imply the hypotheses of `exists_baseTime_stage_uniform` (with `τ = Tm/2`;
the ball `B(y_i, D)` is all of `M i`), whose conclusion, including `(S)`, is kept unchanged. -/
theorem exists_baseTime_stage_uniform_of_totalVolume [NeZero (Module.finrank ℝ E)]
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
        MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) ∧
        ∀ ε > 0, ∀ᶠ k in atTop, ∀ (x : V) (v : TangentSpace 𝓘(ℝ, E) x),
          (1 - ε) * (gQ.restrictOpen V).inner x v v ≤ (G k).inner x v v ∧
          (G k).inner x v v ≤ (1 + ε) * (gQ.restrictOpen V).inner x v v := by
  have hsub : Icc (-(Tm / 2)) 0 ⊆ Ioo (-Tm) Tp := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have huniv : ∀ i, riemannianBallOf (g i 0) (y i) D = univ := fun i =>
    eq_univ_of_forall (hball i)
  exact exists_baseTime_stage_uniform g y (τ := Tm / 2) (by positivity)
    (fun i => (hg i).mono hsub) hcpt (fun i σ hσ z _ => hRm i σ (hsub hσ) z) hc
    (fun i => (huniv i).symm ▸ hvol i) hr hrR hRD

end RicciFlow.Geometry.LocalFlowLimitAdapter

end

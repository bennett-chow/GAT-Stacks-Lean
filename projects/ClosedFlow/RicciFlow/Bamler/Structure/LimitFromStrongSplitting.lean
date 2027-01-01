/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoGoodRegionChildren
import RicciFlow.Bamler.Structure.StrongSplittingProperties
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic

/-! # Splitting off `ℝ^k` in the limit (`Thm_limit_from_strong_splitting`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem
`Thm_limit_from_strong_splitting` (line 5331, ledger Thm15.50), first assertion
(`eq_y_infty_identities`), and its use in the proof of `Prop_eps_reg_codim_2`
(lines 5896–5897): with `n - 1` coordinates the regular part is flat.

## Setting

* `LimitRow E Y`: one row of the setting of Subsection `subsec_setup_limit`, at scale
  `r = 1` (the source rescales to `r = 1`): a closed `E`-manifold with a Ricci flow on
  `D`, the full kernel, a pole `(p, T)`, a tolerance `ε ∈ (0, 1)` with window
  `[T - ε⁻¹, T] ⊆ D`, and the entropy bound `-Y ≤ 𝒩_{p,T}(1)`. Times are original;
  the `𝔽`-limit time `t ≤ 0` corresponds to row time `T + t`, as in
  `CodimTwoBadRowGen.shiftMetric`. `CodimTwoBadRowGen.toLimitRow` forgets the two
  bad-row fields.
* `SliceConvergence X φ t g` (**hypothesis structure, supplied by Lane B**): the smooth
  convergence, along `φ`, of the rows at times `T + t` to a given Riemannian
  `d`-manifold `(N, g)`; it is the content of Paper II, Theorems 9.31 and 9.58 at a
  time `t < 0` strictly below the top, with `(N, g)` the slice `(M', g'_t)` of a regular
  chart of the limit. Fields: spatial charts `chart i : N → M_{φ i}` on open domains
  exhausting `N`, smooth and injective there; `C^∞` convergence on compact sets of the
  coordinate expressions of the pulled back row metrics at time `T + t` to those of `g`;
  a uniform curvature-radius floor at time `T + t` on chart images of compact sets; and
  a uniform lower bound for the conjugate heat kernel `K(p, T; ·, T + t + σ)` on chart
  images of compact sets for `|σ| ≤ η`.

## The frozen statement (first assertion of the theorem)

`LimitFromStrongSplittingStatement E k`: for rows with tolerances `εᵢ → 0`, strong
`(k, εᵢ, 1)`-splitting maps `yⁱ` at `(pᵢ, Tᵢ)`, a subsequence `φ`, a time `t < 0` and
a slice convergence to an `n`-manifold `(N, g)` (`d = dim E`), after passing to a
further subsequence `ψ`, the coordinates converge in `C^∞_loc` to smooth `y∞` on `N` with

  `∇y∞_j · ∇y∞_l = δ_jl`, `∇²y∞_j = 0`, and `∂_t yⁱ_j → 0` on chart images of compacta

(the last is `∂_t y∞_j = 0`, read on the rows, since the slice charts are spatial).

Not formalized here: the heat-kernel identity `eq_K_infty_spatial_symm`, the
completeness of `∇y∞_l` for `Δ ≥ 2`, and the metric-flow splitting for `Δ ≥ 4`. The
statement is slice-wise; one subsequence for all of the space-time `ℛ` is not claimed,
since two slice structures need not be compatible.

## Children (one per proof step) and the glue

* `StrongSplittingSliceCompactnessStatement E k` (Arzelà–Ascoli; "standard local
  derivative estimates and `Prop_properties_splitting_map`").
* `StrongSplittingSliceGramStatement E k` (the Gram `L^p` bound of 12.21 at time
  `T + t`, transported through the density floor; `∇y∞ · ∇y∞ = δ`).
* `StrongSplittingSliceHessianStatement E k` (the weighted Hessian bound of 12.21,
  `∇²y∞ = 0`).
* `StrongSplittingSliceTimeStatement E k` (`∂_t yⁱ = Δ yⁱ → Δ y∞ = 0`).
* `limitFromStrongSplitting_of_children`: the glue, proved.

Proved row-side ingredient of the Gram step: `LimitRow.eventually_gram_integral_le`.

## Consumer

* `SplitFlatnessStatement` (child, Riemannian geometry): on a `d`-manifold, `d - 1`
  smooth functions with orthonormal gradients and vanishing Hessians force `Ric = 0`
  and `R = 0`.
* `RegularChartSliceConvergenceStatement E n` (**Lane B**): every regular chart of an
  `𝔽`-limit of bad rows (`IsBadRowSlabLimit`) has dimension `n` and, at every time
  `s < 0` of the chart, a slice convergence onto `(M', g'_s)`.
* `codimTwoLimitRegularFlatGen_of_limitFromStrongSplitting`: `CodimTwoLimitRegularFlatGen
  E n` over these, proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Rows -/

variable (E) in
/-- One row of the limit setting at scale one: the fields of `CodimTwoBadRowGen`
without the splitting and badness fields. -/
structure LimitRow (Y : ℝ) where
  /-- The closed manifold. -/
  M : Type u
  [topology : TopologicalSpace M]
  [charted : ChartedSpace E M]
  [smooth : IsManifold 𝓘(ℝ, E) ∞ M]
  [t2 : T2Space M]
  [compact : CompactSpace M]
  /-- The time domain. -/
  D : RealTimeInterval
  /-- The solution. -/
  S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D
  interval : OrdConnected D.carrier
  regular : interior D.carrier ⊆ D.regular
  flow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier
  /-- The full kernel on the domain. -/
  K : KernelFunction M
  kernel : IsEvolvingHeatKernelOn S.base.metric D.carrier K
  /-- The pole. -/
  p : M
  /-- The pole time. -/
  T : ℝ
  /-- The tolerance. -/
  tolerance : ℝ
  tolerance_mem : tolerance ∈ Ioo (0 : ℝ) 1
  window : Icc (splittingStart T tolerance 1) T ⊆ D.carrier
  entropy : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p

attribute [instance] LimitRow.topology LimitRow.charted LimitRow.smooth LimitRow.t2
  LimitRow.compact

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- A bad row is a limit row. -/
def CodimTwoBadRowGen.toLimitRow {n : ℕ} {Y : ℝ} (Z : CodimTwoBadRowGen.{u} E n Y) :
    LimitRow.{u} E Y where
  M := Z.M
  D := Z.D
  S := Z.S
  interval := Z.interval
  regular := Z.regular
  flow := Z.flow
  K := Z.K
  kernel := Z.kernel
  p := Z.p
  T := Z.T
  tolerance := Z.tolerance
  tolerance_mem := Z.tolerance_mem
  window := Z.window
  entropy := Z.entropy

/-! ## Row facts and the Gram step on the rows -/

namespace LimitRow

variable {Y : ℝ}

theorem start_lt (Z : LimitRow.{u} E Y) : splittingStart Z.T Z.tolerance 1 < Z.T :=
  (splitting_time_order Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos).1.trans
    (splitting_time_order Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos).2

theorem isSolutionOn (Z : LimitRow.{u} E Y) : IsSolutionOn Z.S :=
  Z.flow.isSolutionOn_of_ordConnected Z.interval Z.start_lt Z.window

theorem heatKernel (Z : LimitRow.{u} E Y) :
    IsEvolvingHeatKernel Z.S.base.metric (splittingStart Z.T Z.tolerance 1) Z.T Z.K :=
  Z.kernel _ _ Z.start_lt Z.window

theorem locallySmooth (Z : LimitRow.{u} E Y) :
    MetricFamilyLocallySmoothOn Z.S.base.metric (splittingStart Z.T Z.tolerance 1) Z.T :=
  metricFamilyLocallySmoothOn_of_locallySmoothOn Z.flow.metric_local_extension Z.window

theorem regularSlab (Z : LimitRow.{u} E Y) :
    Ioo (splittingStart Z.T Z.tolerance 1) Z.T ⊆ Z.D.regular :=
  ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans Z.window)).trans Z.regular

/-- **The Gram step on the rows (Prop 12.21).** For rows with tolerances tending to
zero and strong splitting maps at their tolerances, at a fixed time `t < 0` the
conjugate `L¹` Gram error at time `T + t` tends to zero. -/
theorem eventually_gram_integral_le {X : ℕ → LimitRow.{u} E Y} {k : ℕ}
    {y : ∀ i, Fin k → ℝ → (X i).M → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) {t : ℝ} (ht : t < 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ a b : Fin k,
      (∫ x, |((X i).S.base.metric ((X i).T + t)).inner x
        (gradientFun ((X i).S.base.metric ((X i).T + t)) (y i a ((X i).T + t)) x)
        (gradientFun ((X i).S.base.metric ((X i).T + t)) (y i b ((X i).T + t)) x) -
        (if a = b then 1 else 0)|
        ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p
          ((X i).T + t)) ≤ ε := by
  set e : ℝ := min (1 / 2) (min (-t) (-t)⁻¹) with he
  have hnt : 0 < -t := neg_pos.mpr ht
  have he0 : 0 < e := lt_min (by norm_num) (lt_min hnt (inv_pos.mpr hnt))
  have he1 : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have het : e ≤ -t := (min_le_right _ _).trans (min_le_left _ _)
  have heinv : -t ≤ e⁻¹ := by
    have h1 : e ≤ (-t)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := inv_anti₀ he0 h1
    rwa [inv_inv] at h2
  -- the bound of 12.21 tends to zero with the tolerance
  set B : ℝ → ℝ := fun δ => Real.sqrt (9 * δ / e) * (3 : ℝ) ^ e⁻¹ with hB
  have hBc : Continuous B := by
    simp only [hB]
    fun_prop
  have hB0 : B 0 = 0 := by simp [hB]
  have hBt : Tendsto (fun i => B (X i).tolerance) atTop (𝓝 0) := by
    have := (hBc.tendsto 0).comp hlim
    rwa [hB0] at this
  have hev1 : ∀ᶠ i in atTop, B (X i).tolerance ≤ ε :=
    hBt.eventually (ge_mem_nhds hε)
  have hev2 : ∀ᶠ i in atTop, (X i).tolerance ≤ e ^ 2 / 32 :=
    hlim.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hev1, hev2] with i hi1 hi2 a b
  have htb : (X i).T + t ∈ Icc (splittingStart (X i).T e 1) (splittingEnd (X i).T e 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
    constructor <;> linarith
  have hδ := (X i).tolerance_mem
  have hcarrier : Icc (splittingStart (X i).T (X i).tolerance 1)
      (splittingEnd (X i).T (X i).tolerance 1) ⊆ (X i).D.carrier :=
    (Icc_subset_Icc le_rfl (sub_le_self _ (mul_nonneg hδ.1.le (sq_nonneg _)))).trans (X i).window
  have h := (hy i).gram_rpow_integral_le_on_epsilon_band (X i).isSolutionOn (X i).heatKernel
    (X i).locallySmooth le_rfl le_rfl (X i).regularSlab hcarrier hδ.1 ⟨he0, he1⟩ hi2 one_pos
    htb ⟨le_rfl, (one_le_inv₀ he0).mpr he1.le⟩ a b
  simp only [Real.rpow_one] at h
  exact h.trans hi1

end LimitRow

/-! ## Coordinate expressions -/

/-- The coordinate expression `(z, v, w) ↦ g(dψ v, dψ w)` of a pulled back metric. -/
def rowSliceMetricCoord {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : N → M)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
  fun q => g.inner (ψ (c.symm q.1))
    (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) q.1 q.2.1)
    (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) q.1 q.2.2)

/-- The coordinate expression of a metric on `N`. -/
def sliceMetricCoord {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
  fun q => g.inner (c.symm q.1)
    (mfderiv (𝓡 d) (𝓡 d) c.symm q.1 q.2.1) (mfderiv (𝓡 d) (𝓡 d) c.symm q.1 q.2.2)

/-! ## The hypothesis structure (Lane B) -/

/-- **Smooth convergence of the rows at times `T + t` to `(N, g)` along `φ`** (Paper II,
Theorems 9.31 and 9.58, at a time `t < 0`). See the module docstring. -/
structure SliceConvergence {Y : ℝ} (X : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (t : ℝ)
    {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (g : SmoothRiemannianMetric (𝓡 d) N) where
  /-- The open chart domains. -/
  domain : ℕ → Set N
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust `N`. -/
  exhausts : ∀ K : Set N, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows. -/
  chart : ∀ i, N → (X (φ i)).M
  chart_smooth : ∀ i, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  chart_injOn : ∀ i, InjOn (chart i) (domain i)
  /-- `C^∞` convergence of the pulled back metrics at time `T + t` in every chart. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∀ K ⊆ c.target, IsCompact K →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) p
      (fun i => rowSliceMetricCoord ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (chart i) c)
      (sliceMetricCoord g c)
  /-- A uniform curvature-radius floor on chart images of compact sets. -/
  radius_lower : ∀ K : Set N, IsCompact K → ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ z ∈ K,
    ENNReal.ofReal r ≤ curvatureRadius (X (φ i)).S (chart i z) ((X (φ i)).T + t)
  /-- A uniform lower bound of the conjugate heat kernel on chart images of compact
  sets, on a time window around `T + t`. -/
  density_lower : ∀ K : Set N, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ z ∈ K,
      c ≤ (X (φ i)).K (X (φ i)).p (X (φ i)).T (chart i z) ((X (φ i)).T + t + σ)

/-- `y∞` is a smooth `C^∞_loc` limit of the coordinates at time `T + t` along `φ ∘ ψ`. -/
def SliceConvergence.CoordinateLimit {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
    {t : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (L : SliceConvergence X φ t g) {k : ℕ}
    (y : ∀ i, Fin k → ℝ → (X i).M → ℝ) (ψ : ℕ → ℕ) (yinf : Fin k → N → ℝ) : Prop :=
  (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yinf a)) ∧
  ∀ a, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
    (fun i z => y (φ (ψ i)) a ((X (φ (ψ i))).T + t) (L.chart (ψ i) (c.symm z)))
    (fun z => yinf a (c.symm z))

/-! ## The frozen statement -/

variable (E) in
/-- **`Thm_limit_from_strong_splitting`, identities `eq_y_infty_identities`.** -/
def LimitFromStrongSplittingStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (N : Type u)
      [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ yinf : Fin k → N → ℝ,
        L.CoordinateLimit y ψ yinf ∧
        (∀ a b z, g.inner z (gradientFun g (yinf a) z) (gradientFun g (yinf b) z) =
          if a = b then 1 else 0) ∧
        (∀ a z, hessTensorAt g (yinf a) z = 0) ∧
        (∀ a, ∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
          |deriv (fun s => y (φ (ψ i)) a s (L.chart (ψ i) z)) ((X (φ (ψ i))).T + t)| ≤ ε)

/-! ## Children -/

variable (E) in
/-- **Child (compactness).** A smooth `C^∞_loc` limit of the coordinates exists along a
further subsequence. Source: "standard local derivative estimates and
`Prop_properties_splitting_map`": the Gaussian moments of 12.21 bound `∫ y² dν`, the
density floor turns this into local `L²` bounds, the curvature-radius floor gives
interior parabolic estimates for the heat equation, and the metric convergence
transfers them to chart coordinates; then Arzelà–Ascoli and a diagonal argument. -/
def StrongSplittingSliceCompactnessStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ yinf : Fin k → N → ℝ, L.CoordinateLimit y ψ yinf

variable (E) in
/-- **Child (Gram identity).** Along any subsequence with a coordinate limit,
`∇y∞_a · ∇y∞_b = δ_ab`. Source: 12.21 gives `∫ |∇yᵢ·∇yⱼ - δ| dν_{T+t} → 0`
(`LimitRow.eventually_gram_integral_le`); the density floor bounds `dg ≤ c⁻¹ dν` on
chart images, the chart volumes converge, and the gradients converge locally
uniformly; the limit Gram error vanishes almost everywhere, hence everywhere. -/
def StrongSplittingSliceGramStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ yinf : Fin k → N → ℝ,
      L.CoordinateLimit y ψ yinf →
      ∀ a b z, g.inner z (gradientFun g (yinf a) z) (gradientFun g (yinf b) z) =
        if a = b then 1 else 0

variable (E) in
/-- **Child (Hessian).** Along any subsequence with a coordinate limit, `∇²y∞_a = 0`.
Source: the weighted Hessian bound of 12.21 (`p = q = 0`, `α = 0`) gives
`∫∫ |∇²yᵢ|² dν dt → 0` over a window at `T + t`; the density floor and the interior
estimates (time-Lipschitz `|∇²yᵢ|²`) give `∫_{chart K} |∇²yᵢ|² dg_{T+t} → 0`; the
Hessians converge locally uniformly. -/
def StrongSplittingSliceHessianStatement [NeZero (Module.finrank ℝ E)] (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (N : Type u)
      [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ yinf : Fin k → N → ℝ,
      L.CoordinateLimit y ψ yinf → ∀ a z, hessTensorAt g (yinf a) z = 0

variable (E) in
/-- **Child (time derivative).** Along any subsequence with a coordinate limit,
`∂_t yⁱ → 0` uniformly on chart images of compact sets. Source: `∂_t yⁱ = Δ yⁱ` at
interior band times (eventually `T + t` is one), and `Δ yⁱ ∘ chart → Δ y∞ = tr ∇²y∞ = 0`
by the `C²` convergence of the coordinates and the `C¹` convergence of the metrics. -/
def StrongSplittingSliceTimeStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ yinf : Fin k → N → ℝ,
      L.CoordinateLimit y ψ yinf →
      ∀ a, ∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
        |deriv (fun s => y (φ (ψ i)) a s (L.chart (ψ i) z)) ((X (φ (ψ i))).T + t)| ≤ ε

/-! ## The glue -/

/-- **`Thm_limit_from_strong_splitting`, identities, over the four children.** -/
theorem limitFromStrongSplitting_of_children [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hC : StrongSplittingSliceCompactnessStatement.{u} E k)
    (hG : StrongSplittingSliceGramStatement.{u} E k)
    (hH : StrongSplittingSliceHessianStatement.{u} E k)
    (hT : StrongSplittingSliceTimeStatement.{u} E k) :
    LimitFromStrongSplittingStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d _ N _ _ _ _ _ g hd L
  obtain ⟨ψ, hψ, yinf, hlimit⟩ := hC Y X y hlim hy φ hφ t ht d N g hd L
  exact ⟨ψ, hψ, yinf, hlimit, hG Y X y hlim hy φ hφ t ht d N g hd L ψ hψ yinf hlimit,
    hH Y X y hlim hy φ hφ t ht d N g hd L ψ hψ yinf hlimit,
    hT Y X y hlim hy φ hφ t ht d N g hd L ψ hψ yinf hlimit⟩

/-! ## The consumer: flatness of the regular part -/

/-- **Child (flatness).** On a `d`-manifold, `d - 1` smooth functions with orthonormal
gradients and vanishing Hessians force `Ric = 0` and `R = 0`. Proof: by the Ricci
identity `Rm(·, ·)∇y_a = 0`; completing `∇y_1, …, ∇y_{d-1}` by a unit normal `e`,
`Rm(X, Y, Z, W) = 0` whenever `Z` or `W` is some `∇y_a` (skew symmetry), and
`Rm(X, Y, e, e) = 0`; so `Rm = 0`. -/
def SplitFlatnessStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (N : Type u)
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (k : ℕ), k + 1 = d →
    ∀ yinf : Fin k → N → ℝ, (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
    (∀ a b z, g.inner z (gradientFun g (yinf a) z) (gradientFun g (yinf b) z) =
      if a = b then 1 else 0) →
    (∀ a z, hessTensorAt g (yinf a) z = 0) →
    ∀ z, metricRicciAt g z = 0 ∧ metricScalarAt g z = 0

variable (E) in
/-- **Lane B (Paper II, Theorems 9.31 and 9.58, below the top).** Every regular chart of
an `𝔽`-limit of bad rows has dimension `n` and, at every chart time `s < 0`, the rows at
times `Tᵢ + s` converge smoothly along `φ` to the chart slice `(M', g'_s)`. -/
def RegularChartSliceConvergenceStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < 0 →
        c.dim = n ∧
        Nonempty (SliceConvergence (fun i => (X i).toLimitRow) φ s (c.metric s))

/-- **Consumer: the regular part of an `𝔽`-limit of bad rows is flat below the top**
(lines 5896–5897), over the frozen statement with `n - 1` coordinates, the flatness
child and Lane B's slice convergence. -/
theorem codimTwoLimitRegularFlatGen_of_limitFromStrongSplitting {n : ℕ}
    (hP : RegularChartSliceConvergenceStatement.{u} E n)
    (hL : LimitFromStrongSplittingStatement.{u} E ((n : ℤ) - 1).toNat)
    (hF : SplitFlatnessStatement.{u}) :
    CodimTwoLimitRegularFlatGen.{u} E n := by
  intro hne hdim Y X hlim φ R C hlimit c s hs hs0 z
  obtain ⟨hcd, ⟨L⟩⟩ := hP hdim Y X hlim φ R C hlimit c s hs hs0
  choose yy hyy using fun i => (X i).split
  have hn : 0 < n := hdim ▸ Nat.pos_of_ne_zero hne.out
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨-, -, yinf, ⟨hsm, -⟩, hgram, hhess, -⟩ :=
    hL Y (fun i => (X i).toLimitRow) yy hlim hyy φ hlimit.1 s hs0 c.dim c.Carrier
      (c.metric s) (by omega) L
  exact (hF c.dim c.Carrier (c.metric s) _ (by omega) yinf hsm hgram hhess z).2

end RicciFlow.Bamler.Structure

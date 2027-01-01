/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildren

/-! # Child (3B) of the charts development, split: the evolved charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7290–7294 ("the maps `U^* → Mᵢ × {0}` … have image contained in a time-`0`-ball around
`xᵢ` … and subsequentially converge in (eq_CG_to_Eucl) to an isometric embedding"). The frozen
parent is `WeakBckwdsDevEvolvedChartsStatement` (`WeakBckwdsDevChartsDevelopChildren.lean`).

The evolved charts are `Φⱼ ≈ ψᵢ⁻¹ ∘ chartⱼ`, `i = L.subsequence (ξ j)`: the time-`tᵢ` charts of
`L`, read at the final time `Tᵢ` through the Euclidean charts `ψᵢ` of hypothesis (v). The
children:

* (B1) `WeakBckwdsDevSlabDriftStatement`: small curvature on the forward slab over a set `K`
  makes `g_{Tᵢ}` and `g_{tᵢ}` uniformly comparable at the chart images of `K` (metric ODE);
* (B2) `WeakBckwdsDevFinalSliceConvergesStatement`: `chartⱼ^* g_{Tᵢ} → g∞` smoothly on `V`
  (window convergence at `tᵢ`, Shi's local estimates on the slab, integration in time);
* (B3) `WeakBckwdsDevEvolvedAnchorStatement`: each compact `K ⊆ V` has chart images inside
  `ψᵢ(B(0, ρ_K))` (paths in `V`, the drift, `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R`, path lifting through `ψᵢ`);
* (B5) `WeakBckwdsDevChartTransferStatement` (generic in the rows): maps into rows with these
  two properties, read through almost Euclidean charts, give the evolved charts.

(B4) `weakBckwdsDevEvolvedCharts_of_children` closes the parent over (B1), (B2), (B3), (B5).

**Refute note on the anchoring.** The source asserts a *uniform* ball for all of `U^*`. We only
posit it on compact subsets of `V`: `V` may have infinite intrinsic diameter (a spiral strip
with compact closure), the slab control holds only on `chartⱼ(closure V)`, and a `C⁰`-almost
isometry of a thin long strip can turn by an unbounded angle, so the uniform claim is not
evidently implied by the hypotheses. Per-compact anchoring is what the conclusion needs: it is
pointwise and compact-local, and (B5) builds `Φⱼ` with a cutoff along an exhaustion of `V`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Vocabulary -/

/-- `(1 - λ) g_{tᵢ} ≤ g_{Tᵢ} ≤ (1 + λ) g_{tᵢ}` at the chart images of `K`, eventually in `j`
for every `λ > 0`, with `i = L.subsequence (ξ j)`. -/
def WeakBckwdsDevSlabDrift {n k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
    (L : SplitConeLimitGen n k m X y t) (ξ : ℕ → ℕ) (K : Set L.Limit) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ᶠ j in atTop, ∀ w ∈ K,
    ∀ v : TangentSpace 𝓘(ℝ, E) (L.chart (ξ j) w),
      (1 - lam) * ((X (L.subsequence (ξ j))).data.S.base.metric
          (t (L.subsequence (ξ j)))).inner (L.chart (ξ j) w) v v ≤
        ((X (L.subsequence (ξ j))).data.S.base.metric
          (X (L.subsequence (ξ j))).time).inner (L.chart (ξ j) w) v v ∧
      ((X (L.subsequence (ξ j))).data.S.base.metric
          (X (L.subsequence (ξ j))).time).inner (L.chart (ξ j) w) v v ≤
        (1 + lam) * ((X (L.subsequence (ξ j))).data.S.base.metric
          (t (L.subsequence (ξ j)))).inner (L.chart (ξ j) w) v v

/-- `F j ^* g_{T j} → g` smoothly on `V`: in every chart `c`, on every compact `K` of the chart
target mapped into `V`, the coefficients of the time-`T j` row metric pulled back by `F j`
converge to those of `g` in every `C^p` norm (unit vectors in the last two slots). -/
def WeakBckwdsDevRowPullbackConverges {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (V : Set M) (Z : ℕ → ClosedUnitRicciSource.{u} E)
    (T : ℕ → ℝ) (F : ∀ j, M → (Z j).data.M) : Prop :=
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ K ⊆ c.target, IsCompact K → c.symm '' K ⊆ V →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) p
      (fun j q => rowMetricCoord (Z j).data.S.base.metric (T j) (F j) c (0, q))
      (fun q => limitMetricCoord g c (0, q))

/-! ## The children -/

variable (E) in
/-- **Child (B1): metric drift across the forward slab** (line 7291, the slab between the
slice and the final time). If `|Rm| → 0` uniformly on the forward slab over `K`, then
`g_{Tᵢ}` and `g_{tᵢ}` are eventually `(1 ± λ)`-comparable at the chart images of `K`.

*Why true.* `∂ₛ g = -2 Ric` and `|Ric(v, v)| ≤ (n - 1)|Rm| g(v, v)` give
`|log g_{Tᵢ}(v, v) - log g_{tᵢ}(v, v)| ≤ 2 n κ (Tᵢ - tᵢ) ≤ 4 n κ` on the regular slab
`[tᵢ, Tᵢ] ⊆ [kernelStartᵢ, Tᵢ]` (`ricciFlow_pointwise_log_drift`).

*Refute note.* Static rows: equality. Only the row hypotheses `regular`, `kernel_start` and
`window_tendsto` (the slab is eventually regular) and `Tᵢ - tᵢ ∈ [1, 2]` are used. -/
def WeakBckwdsDevSlabDriftStatement : Prop :=
  ∀ n : ℕ, ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ ξ : ℕ → ℕ, StrictMono ξ →
  ∀ K : Set L.Limit, WeakBckwdsDevSlabSmall L ξ K → WeakBckwdsDevSlabDrift L ξ K

variable (E) in
/-- **Child (B2): the final-time metrics converge on `V`** (lines 7291–7293). Under the
hypotheses of (3B), small curvature and the drift (B1) over `closure V`, the time-`Tᵢ` metrics
pulled back by the time-`tᵢ` charts converge smoothly to `g∞` on `V`.

*Why true.* `L.metric_converges` gives `C^∞` convergence of `chartⱼ^* g(tᵢ + s)` for
`|s| ≤ η(K)` on compacts of the chart targets. For `K ⊆ V` compact, a fixed `g∞`-neighbourhood
of `K` lies in `V`; its chart images contain time-`s` balls of fixed radius about
`chartⱼ(K)` for `s ∈ [tᵢ, Tᵢ]` (near isometry at `tᵢ`, drift (B1)), on which `|Rm| ≤ ηⱼ → 0`
(`SlabSmall`). Shi's local estimates on `[tᵢ + η/2, Tᵢ]` give `|∇^k Rm| ≤ C_k ηⱼ`, and
integrating `∂ₛ g = -2 Ric` over `[tᵢ + η/2, Tᵢ]` (length `≤ 2`) moves the coefficients by
`o(1)` in every `C^p` norm; at `s = η/2` they already converge to `g∞`.

*Refute note.* The derivatives in `MapCPConvergenceOn` are taken at points of `K`, where the
coordinate functions are determined by `chartⱼ` near `c⁻¹(K) ⊆ V`; `chartⱼ` is smooth there
eventually (`exhausts`). No control outside `closure V` is needed: Shi is local, forward in
time, and only uses curvature on balls inside `chartⱼ(V)`. -/
def WeakBckwdsDevFinalSliceConvergesStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ ξ : ℕ → ℕ, StrictMono ξ →
  ∀ V : Set L.Limit, IsOpen V → IsCompact (closure V) →
    WeakBckwdsDevSlabSmall L ξ (closure V) → WeakBckwdsDevSlabDrift L ξ (closure V) →
    WeakBckwdsDevRowPullbackConverges L.metric V (fun j => X (L.subsequence (ξ j)))
      (fun j => (X (L.subsequence (ξ j))).time) (fun j => L.chart (ξ j))

variable (E) in
/-- **Child (B3): anchoring in a fixed Euclidean ball** (line 7292, "image contained in a
time-`0`-ball around `xᵢ` of uniformly bounded diameter"). Under the hypotheses of (3B) and
the drift (B1) over `closure V`, every compact `K ⊆ V` has a radius `ρ` with
`chartⱼ(K) ⊆ ψᵢ(B(0, ρ))` for large `j`.

*Why true.* `V` is open and connected, hence path connected, and `K` is covered by finitely
many coordinate balls, so the `g∞`-length of paths in `V` from `x₀` to points of `K` is bounded
by some `ℓ_K`; the same holds from `zⱼ` (`zⱼ → x₀ ∈ V`). Their chart images have `g_{tᵢ}`-length
`≤ 2 ℓ_K` (order `0` of `metric_converges`) and `g_{Tᵢ}`-length `≤ 4 ℓ_K` (B1), so with
`chartⱼ(zⱼ) = x'ᵢ` and `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R` we get `d_{Tᵢ}(xᵢ, chartⱼ(K)) ≤ R + 4 ℓ_K`. By
(v) `ψᵢ` is eventually a local diffeomorphism on `B̄(0, 3r)` with `ψᵢ^* g_{Tᵢ}` within a factor
`2` of `δ` and `ψᵢ(0) = xᵢ`; lifting time-`Tᵢ` curves from `xᵢ` gives
`B_{Tᵢ}(xᵢ, r) ⊆ ψᵢ(B(0, 3r))`. Take `ρ = 3 (R + 4 ℓ_K) + 3`.

*Refute note.* Per compact, not uniform on `V` (see the module docstring). -/
def WeakBckwdsDevEvolvedAnchorStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
  ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (x₀ : L.Limit) (z : ℕ → L.Limit), Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    WeakBckwdsDevSlabDrift L ξ (closure V) →
    ∀ K ⊆ V, IsCompact K → ∃ ρ : ℝ, ∀ᶠ j in atTop, ∀ w ∈ K,
      ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
        ψ (L.subsequence (ξ j)) v = L.chart (ξ j) w

variable (E) in
/-- **Child (B5): transfer through almost Euclidean charts** (generic in the rows; line 7292,
"converge in (eq_CG_to_Eucl)"). Let `ψⱼ : Uⱼ → Zⱼ` be charts converging to `(ℝⁿ, δ)` at the
times `Tⱼ` (`EuclideanChartsConverge`). If maps `Fⱼ` from an `n`-manifold are eventually smooth
on an open `V`, `Fⱼ^* g_{Tⱼ} → g` smoothly on `V`, and every compact `K ⊆ V` is eventually
mapped into `ψⱼ(B(0, ρ_K))`, then there are maps `Φⱼ` into `ℝⁿ`, eventually smooth on `V`,
pointwise bounded, with `Φⱼ^* δ → g` smoothly on `V` and pointwise on tangent vectors.

*Why true.* By the `C⁰` part of (v) and `finrank E = n`, `dψⱼ` is eventually invertible on
each `B̄(0, ρ)`, so `ψⱼ⁻¹` (inverse on `Uⱼ`, injective) is smooth near `Fⱼ(K)` (inverse
function theorem). Exhaust `V` by compacts `K_m ⊆ int K_{m+1}`; for `j ≥ N_m` the above holds on
`K_{m+1}`; with `m(j) → ∞` and a cutoff `χ_m` (`1` near `K_m`, support in `int K_{m+1}`) put
`Φⱼ = χ_{m(j)} · ψⱼ⁻¹ ∘ Fⱼ`, smooth on `V`. On a fixed compact `Φⱼ = ψⱼ⁻¹ ∘ Fⱼ` eventually. With
`Aⱼ = Φⱼ ∘ c⁻¹` and `hⱼ = ψⱼ^* g_{Tⱼ} → δ` in `C^∞`: `Aⱼ^* hⱼ = (Fⱼ ∘ c⁻¹)^* g_{Tⱼ} → g_c`, so the
Christoffel identity `∂²Aⱼ = Γ(Aⱼ^* hⱼ) ∂Aⱼ - Γ(hⱼ)(Aⱼ)(∂Aⱼ, ∂Aⱼ)` bounds `Aⱼ` in every `C^p`,
and `Aⱼ^* δ - Aⱼ^* hⱼ = Aⱼ^*(δ - hⱼ) → 0` in every `C^p`. The pointwise bound is `‖Φⱼ x‖ ≤ ρ_{{x}}`;
the pointwise inner products follow from order `0` in the chart at `x`.

*Refute note.* `n = 0` is trivial. The dimension hypothesis is needed for the inverse function
theorem. The cutoff is needed: `ψⱼ⁻¹ ∘ Fⱼ` need not be defined on all of `V` for any `j`. -/
def WeakBckwdsDevChartTransferStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n →
  ∀ (Z : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ j, (Z j).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ j, EuclideanSpace ℝ (Fin n) → (Z j).data.M),
  EuclideanChartsConverge Z n T p U ψ →
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (V : Set M), IsOpen V →
  ∀ F : ∀ j, M → (Z j).data.M,
    (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (F j) V) →
    WeakBckwdsDevRowPullbackConverges g V Z T F →
    (∀ K ⊆ V, IsCompact K → ∃ ρ : ℝ, ∀ᶠ j in atTop, ∀ w ∈ K,
      ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ψ j v = F j w) →
    ∃ Φ : ℕ → M → EuclideanSpace ℝ (Fin n),
      (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Φ j) V) ∧
      (∀ x ∈ V, ∃ C : ℝ, ∀ᶠ j in atTop, ‖Φ j x‖ ≤ C) ∧
      WeakBckwdsDevPullbackConverges g V Φ ∧
      ∀ x ∈ V, ∀ v w : TangentSpace (𝓡 n) x,
        Tendsto (fun j => @inner ℝ (EuclideanSpace ℝ (Fin n)) _
          (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ j) x v)
          (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ j) x w)) atTop
          (𝓝 (g.inner x v w))

/-! ## (B4): the closure -/

/-- **(B4) `WeakBckwdsDevEvolvedChartsStatement` over (B1), (B2), (B3), (B5).** The drift (B1)
over `closure V` feeds (B2) and (B3); the time-`tᵢ` charts are eventually smooth on `V`
(`exhausts`, `chart_smooth`); (B5) along the rows `X ∘ L.subsequence ∘ ξ` (whose Euclidean
charts still converge) gives the evolved charts. -/
theorem weakBckwdsDevEvolvedCharts_of_children
    (h1 : WeakBckwdsDevSlabDriftStatement.{u} E)
    (h2 : WeakBckwdsDevFinalSliceConvergesStatement.{u} E)
    (h3 : WeakBckwdsDevEvolvedAnchorStatement.{u} E)
    (h5 : WeakBckwdsDevChartTransferStatement.{u} E) :
    WeakBckwdsDevEvolvedChartsStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist ξ hξ _θ₀ x₀ z _hsec hz hch _hcurv
    V hVo hVc hx₀ hcl _hsub hslab
  have hdrift := h1 n Y X D ε y U ψ hrows t ht L ξ hξ (closure V) hslab
  have hconv := h2 n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hslab hdrift
  have hanch := h3 n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist ξ hξ x₀ z hz hch V hVo
    hVc hx₀ hcl hdrift
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hsm : ∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart (ξ j)) V := by
    filter_upwards [hξ.tendsto_atTop.eventually (L.exhausts _ hcl)] with j hj
    exact (L.chart_smooth (ξ j)).mono (subset_closure.trans hj)
  exact h5 n hdim _ _ _ _ _ (hrows.charts.comp hσ) L.Limit L.metric V hVo
    (fun j => L.chart (ξ j)) hsm hconv hanch

end RicciFlow.Bamler.Structure

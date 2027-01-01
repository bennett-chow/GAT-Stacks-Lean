/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChildren

/-! # Child (3) of the flat development, split: the charts develop near `x''∞`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7293–7296. The frozen parent is `WeakBckwdsDevChartsDevelopStatement`
(`WeakBckwdsDevChildren.lean`): every connected open `V ∋ x₀` with compact closure in the
cone sector carries a smooth local isometry into `ℝⁿ`.

The source's argument, step by step, and the children here:

* (3A) `WeakBckwdsDevForwardSlabStatement` (rows): over the chart images of `closure V` the
  curvature is small on the whole forward slab `[tᵢ, Tᵢ]` (lines 7293–7294: the flow of `∂_𝔱`
  on the static regular part is an isometry, and pseudolocality near the final time);
* (3B) `WeakBckwdsDevEvolvedChartsStatement` (rows): the evolved charts
  `Φⱼ = ψᵢ⁻¹ ∘ chartⱼ` (time-`tᵢ` charts of `L` read at time `Tᵢ` through the Euclidean
  charts of (v)) are eventually smooth on `V`, pointwise bounded, and their pulled back
  Euclidean metrics converge smoothly to `g∞` (line 7295, "image contained in a time-`0` ball
  around `xᵢ` of uniformly bounded diameter");
* (3E) `WeakBckwdsDevPullbackDerivBoundStatement` (generic): smooth convergence of the
  pulled back metrics bounds every derivative of order `≥ 1` (Christoffel identity);
* (3C) `WeakBckwdsDevSmoothSubseqStatement` (generic): Arzelà–Ascoli in `C^∞`;
* (3D) `weakBckwdsDevIsFlatChartOn_of_limits` (generic, **proved**): a smooth limit with
  converging differentials of maps whose pulled back metrics converge to `g` is a local
  isometry (line 7295, "converge … to an isometric embedding").

`weakBckwdsDevChartsDevelop_of_children` closes the parent over (3A), (3B), (3E), (3C).

**Refute notes on the parent.** True as frozen, and non-vacuous (flat tori of growing size
are rows; their cone limits have a link circle of length `2π`). The quantifier order
(`∀ V, ∃ G`) is what the glue child (4) consumes, verbatim. A sector over a link circle of
length `2πα` has a development on every such `V` iff `α ∈ ℤ₊`, so the parent carries the
content of the lemma (`α = 1`), as in the source. The parent's `L` is an arbitrary
`SplitConeLimitGen`, whose metric convergence holds only in a window `±η(K)` around the
slices; the forward control (3A) therefore needs the static spacetime structure of the
`𝔽`-limit, not pseudolocality alone (pseudolocality from time `tᵢ` reaches time `Tᵢ` only at
points of distance `≳ 1/ε` from the axis; `V` may come within distance `≈ 1` of it).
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

/-- `|Rm| ≤ η` eventually on the forward slab over the chart images of `K`: for large `j`,
every `w ∈ K` lies in the chart domain and `|Rm|(chartⱼ w, s) ≤ η` for `s ∈ [tᵢ, Tᵢ]`, with
`i = L.subsequence (ξ j)`. -/
def WeakBckwdsDevSlabSmall {n k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
    (L : SplitConeLimitGen n k m X y t) (ξ : ℕ → ℕ) (K : Set L.Limit) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ w ∈ K, w ∈ L.domain (ξ j) ∧
    ∀ s ∈ Icc (t (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time,
      Real.sqrt (normSq0S ((X (L.subsequence (ξ j))).data.S.base.metric s)
        (L.chart (ξ j) w) 4
        ((X (L.subsequence (ξ j))).data.S.base.rm04 s (L.chart (ξ j) w))) ≤ η

/-- The coefficients of the pulled back Euclidean metric `Φ^* δ` in a chart `c`:
`(z, u, u') ↦ ⟨d(Φ ∘ c⁻¹)_z u, d(Φ ∘ c⁻¹)_z u'⟩`. -/
def weakBckwdsDevPullbackCoord {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (Φ : M → EuclideanSpace ℝ (Fin n))
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
  fun q => inner ℝ (fderiv ℝ (fun z => Φ (c.symm z)) q.1 q.2.1)
    (fderiv ℝ (fun z => Φ (c.symm z)) q.1 q.2.2)

/-- `Φⱼ^* δ → g` smoothly on `V`: in every chart, on every compact `K` of the chart target
mapped into `V`, the pulled back coefficients converge to those of `g` in every `C^p` norm
(unit vectors in the last two slots). -/
def WeakBckwdsDevPullbackConverges {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (V : Set M)
    (Φ : ℕ → M → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ K ⊆ c.target, IsCompact K → c.symm '' K ⊆ V →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) p
      (fun j => weakBckwdsDevPullbackCoord (Φ j) c) (fun q => limitMetricCoord g c (0, q))

/-- Uniform chart bounds on every derivative of order `m ≥ 1`, eventually in `j`, on every
compact `K` of a chart target mapped into `V`. -/
def WeakBckwdsDevChartDerivBounded {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (V : Set M)
    (Φ : ℕ → M → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ K ⊆ c.target, IsCompact K → c.symm '' K ⊆ V →
    ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (fun z => Φ j (c.symm z)) z‖ ≤ C

/-! ## The children -/

/-- **Child (3A): small curvature on the forward slab** (Bamler III, lines 7293–7294).
Under the hypotheses of child (3), `|Rm| → 0` uniformly on the forward slab
`{(chartⱼ w, s) : w ∈ closure V, s ∈ [tᵢ, Tᵢ]}`.

*Why true.* The regular part of the `𝔽`-limit is static, `(M'∞ × ℝ^{n-2}) × ℝ₋`, and the
convergence is smooth on its compact subsets (Paper II, Theorem 9.31); the points of
`closure V` have bounded potential, so they and their `∂_𝔱`-flow lines up to time `-δ` lie in
a compact subset of the regular part, where the limit is flat. On `[-δ, 0]`, pseudolocality
at scale `≈ dist(V, axis)` (choose `δ` small) bounds the curvature, Shi's estimate bounds
`∂ₜ Rm`, and the flat limit at time `-δ'` makes `|Rm|` small up to the final time.

*Refute note.* Not derivable from `L` alone: its metric convergence holds only in a window
`±η(K)` around the slices, and pseudolocality from time `tᵢ` reaches `Tᵢ` only far from the
axis. The proof needs the static spacetime limit (or an equivalent row input). -/
def WeakBckwdsDevForwardSlabStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
  ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    closure V ⊆ L.sector θ₀ → WeakBckwdsDevSlabSmall L ξ (closure V)

/-- **Child (3B): the evolved charts** (Bamler III, line 7295). Under the hypotheses of
child (3) and small curvature on the forward slab over `closure V` (child (3A)), there are
maps `Φⱼ : L.Limit → ℝⁿ`, eventually smooth on `V`, pointwise bounded on `V`, whose pulled
back Euclidean metrics converge smoothly to `g∞` on `V` (and pointwise on tangent vectors).

*Why true.* Take `Φⱼ = ψᵢ⁻¹ ∘ chartⱼ` (`i = L.subsequence (ξ j)`, `ψᵢ` the time-`Tᵢ` charts
of (v)). Small `|Rm|` on the slab gives `|∂ₛ g| ≤ 2(n-1)η g`, so `g_{Tᵢ} ≈ g_{tᵢ}` over
`chartⱼ(closure V)`; with Shi's local estimates (initial derivatives from the window
convergence) and local smooth compactness of the slab flows, whose limits are flat, hence
static, `chartⱼ^* g_{Tᵢ} → g∞` in `C^∞` on compacts of `V`. Path-connectedness of `V`, the
chart identities at `zⱼ → x₀ ∈ V` and `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R` keep `chartⱼ(V)` in a fixed
time-`Tᵢ` ball about `xᵢ`, inside `ψᵢ(Uᵢ)` for large `j`; (v) then gives smoothness, the
pointwise bound, and `(ψᵢ⁻¹)^* δ ≈ g_{Tᵢ}` in `C^∞`.

*Refute note.* Not trivially satisfiable: with (3E), (3C) and (3D) it yields the parent.
Estimated above 400 lines; split further (metric ODE under small curvature, Shi and local
compactness on the slab, anchoring in a time-`Tᵢ` ball) before proving. -/
def WeakBckwdsDevEvolvedChartsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
  ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    closure V ⊆ L.sector θ₀ → WeakBckwdsDevSlabSmall L ξ (closure V) →
    ∃ Φ : ℕ → L.Limit → EuclideanSpace ℝ (Fin n),
      (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Φ j) V) ∧
      (∀ x ∈ V, ∃ C : ℝ, ∀ᶠ j in atTop, ‖Φ j x‖ ≤ C) ∧
      WeakBckwdsDevPullbackConverges L.metric V Φ ∧
      ∀ x ∈ V, ∀ v w : TangentSpace (𝓡 n) x,
        Tendsto (fun j => @inner ℝ (EuclideanSpace ℝ (Fin n)) _
          (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ j) x v)
          (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ j) x w)) atTop
          (𝓝 (L.metric.inner x v w))

/-- **Child (3E): derivative bounds from metric convergence** (generic). If maps `Φⱼ` from an
`n`-manifold into `ℝⁿ` are eventually smooth on an open `V` and `Φⱼ^* δ → g` smoothly on `V`,
then all chart derivatives of order `≥ 1` are eventually uniformly bounded on compacts.

*Why true.* Order one: `|d(Φⱼ ∘ c⁻¹) u|² = hⱼ(u, u)` with `hⱼ → g_c` uniformly. Since
`hⱼ → g_c` is uniformly positive, `d(Φⱼ ∘ c⁻¹)` is invertible, and differentiating
`⟨∂ₐΦ, ∂_bΦ⟩ = hⱼ,ab` gives the exact identity `∂ₐ∂_b Φ = Γ(hⱼ)ᶜₐ_b ∂_c Φ`; induction on the
order bounds `∂^{m+1} Φ` by `C^m` norms of `hⱼ` and `hⱼ⁻¹`. Estimated 250–400 lines. -/
def WeakBckwdsDevPullbackDerivBoundStatement : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothRiemannianMetric (𝓡 n) M) (V : Set M), IsOpen V →
  ∀ Φ : ℕ → M → EuclideanSpace ℝ (Fin n),
    (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Φ j) V) →
    WeakBckwdsDevPullbackConverges g V Φ → WeakBckwdsDevChartDerivBounded V Φ

/-- **Child (3C): Arzelà–Ascoli in `C^∞`** (generic). Maps from a σ-compact `n`-manifold into
`ℝⁿ`, eventually smooth on an open `V`, pointwise bounded on `V` and with eventually uniform
chart bounds on all derivatives of order `≥ 1`, have a subsequence and a map `G`, smooth on
`V`, whose differentials at every point of `V` are the limits of theirs.

*Why true.* `V` is second countable (an open subset of a σ-compact manifold), so it is
covered by countably many closed coordinate balls `c⁻¹(K)` with `K` convex. On each, the
order-`m+1` bounds make the order-`m` derivatives equi-Lipschitz, and the order-`1` bound
with the pointwise bound makes the maps bounded; Arzelà–Ascoli and a diagonal subsequence give
`C^m` convergence on each ball for each `m`, so the limit is smooth on `V`, and
`mfderiv Φⱼ x = d(Φⱼ ∘ c⁻¹)_{c x} ∘ dcₓ` converges. Estimated 300–400 lines. -/
def WeakBckwdsDevSmoothSubseqStatement : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] (V : Set M), IsOpen V →
  ∀ Φ : ℕ → M → EuclideanSpace ℝ (Fin n),
    (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Φ j) V) →
    (∀ x ∈ V, ∃ C : ℝ, ∀ᶠ j in atTop, ‖Φ j x‖ ≤ C) →
    WeakBckwdsDevChartDerivBounded V Φ →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : M → EuclideanSpace ℝ (Fin n),
      ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G V ∧
      ∀ x ∈ V, ∀ v : TangentSpace (𝓡 n) x,
        Tendsto (β := EuclideanSpace ℝ (Fin n))
          (fun j => mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ (φ j)) x v) atTop
          (𝓝 (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G x v))

/-- **Child (3D), proved: a limit of almost isometries is a local isometry** (generic). If
`G` is smooth on `V`, the differentials of `Φⱼ` converge to those of `G` on `V`, and the
pulled back inner products of `Φⱼ` converge to `g`, then `G` is a smooth local isometry of
`(V, g)` into `ℝⁿ`. -/
theorem weakBckwdsDevIsFlatChartOn_of_limits {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (V : Set M)
    (Φ : ℕ → M → EuclideanSpace ℝ (Fin n)) (G : M → EuclideanSpace ℝ (Fin n))
    (hG : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G V)
    (hd : ∀ x ∈ V, ∀ v : TangentSpace (𝓡 n) x,
      Tendsto (β := EuclideanSpace ℝ (Fin n))
        (fun j => mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ j) x v) atTop
        (𝓝 (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G x v)))
    (hin : ∀ x ∈ V, ∀ v w : TangentSpace (𝓡 n) x,
      Tendsto (fun j => @inner ℝ (EuclideanSpace ℝ (Fin n)) _
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ j) x v)
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ j) x w)) atTop
        (𝓝 (g.inner x v w))) :
    WeakBckwdsDevIsFlatChartOn g V G :=
  ⟨hG, fun x hx v w => tendsto_nhds_unique ((hd x hx v).inner (hd x hx w)) (hin x hx v w)⟩

/-! ## The closure -/

/-- **`WeakBckwdsDevChartsDevelopStatement` over children (3A), (3B), (3E), (3C).** Small
curvature on the forward slab (3A) makes the evolved charts almost isometric (3B); their
derivatives are bounded (3E), a subsequence converges smoothly (3C), and the limit is a local
isometry (3D). -/
theorem weakBckwdsDevChartsDevelop_of_children
    (hA : WeakBckwdsDevForwardSlabStatement.{u} E)
    (hB : WeakBckwdsDevEvolvedChartsStatement.{u} E)
    (hE : WeakBckwdsDevPullbackDerivBoundStatement.{u})
    (hC : WeakBckwdsDevSmoothSubseqStatement.{u}) :
    WeakBckwdsDevChartsDevelopStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub
  have hslab := hA n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz
    hch hcurv V hVo hVc hx₀ hcl hsub
  obtain ⟨Φ, hsm, hbd, hcoef, hinner⟩ := hB n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist
    ξ hξ θ₀ x₀ z hsec hz hch hcurv V hVo hVc hx₀ hcl hsub hslab
  have hder := hE n L.Limit L.metric V hVo Φ hsm hcoef
  obtain ⟨φ, hφ, G, hG, hdG⟩ := hC n L.Limit V hVo Φ hsm hbd hder
  exact ⟨G, weakBckwdsDevIsFlatChartOn_of_limits L.metric V (fun j => Φ (φ j)) G hG hdG
    fun x hx v w => (hinner x hx v w).comp hφ.tendsto_atTop⟩

end RicciFlow.Bamler.Structure

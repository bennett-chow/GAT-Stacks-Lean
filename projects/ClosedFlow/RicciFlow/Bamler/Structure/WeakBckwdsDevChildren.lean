/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoThreaded

/-! # The flat development of `Lem_weak_bckwds_pseudo`: frozen top-down split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7183–7298. The parent is `WeakBckwdsFlatDevelopmentWAStatement`
(`LemWeakBckwdsPseudoThreaded.lean`): under the working assumption at `Δ = 2`, rows with
hypotheses (i)–(v) have *some* cone limit `L`, a link point `θ₀` and a map `F` that is a
smooth local isometry on the cone sector over the component of `θ₀`.

The children, in the order the source uses them:

* (0) `WeakBckwdsDevPointedLimitStatement` (lines 7186–7199): a cone limit that is
  row-maximal (`SplitStaticLimitGen.IsRowMaximal`: Gaussian mass one, and row points with a
  curvature-radius floor and a potential bound are chart images of a compact set);
* (1) `WeakBckwdsDevFarPointStatement` (Claim `Cl_x_p_i_existence`, lines 7213–7238);
* (2) `WeakBckwdsDevNoExpansionStatement` (Claim `Cl_x_pp_no_expansion`, lines 7240–7290);
* (3) `WeakBckwdsDevChartsDevelopStatement` (lines 7293–7296): near `x''∞`, every connected,
  relatively compact open subset of the sector develops isometrically into `ℝⁿ`;
* (4) `WeakBckwdsDevGlueStatement` (line 7297, pure geometry, no rows): such developments
  glue to a development of a connected open set;
* (5) `WeakBckwdsDevSectorOpenStatement` (implicit at line 7297): the sector is open.

`weakBckwdsFlatDevelopmentWA_of_children` closes the parent over (0)–(5). Connectedness of
the sector is proved here (`SplitConeLimitGen.isPreconnected_sector`).

**Holonomy.** (4) needs no simple connectivity: its hypothesis supplies a development on
*every* connected relatively compact open `V ∋ x₀`, including those that wind around the
axis. A sector with nontrivial holonomy has no development on such a `V`, so for it the
hypothesis of (4) fails; gluing along a nested exhaustion by connected sets through `x₀`,
normalized at `x₀`, uses only rigidity of local isometries into `ℝⁿ`.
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

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Vocabulary -/

/-- The distance `d_s(a, b)` of the time-`s` metric of a row. -/
def weakBckwdsDevDist (X : ClosedUnitRicciSource.{u} E) (s : ℝ) (a b : X.data.M) : ℝ :=
  (riemannianEDistOf (X.data.S.base.metric s) a b).toReal

/-- `d_{W₁}^{g_s}(ν_{p,T; s}, ν_{q,T; s}) ≥ A`, in Kantorovich–Rubinstein form (attained on
the compact row): some `1`-Lipschitz function for `d_s` separates the two conjugate heat
kernels, based at the pole `(p, T)` and at `(q, T)`, by at least `A` (line 7216 (b)). -/
def WeakBckwdsDevKernelFar (X : ClosedUnitRicciSource.{u} E) (s A : ℝ) (q : X.data.M) :
    Prop :=
  ∃ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s a b) ∧
    A ≤ (∫ z, h z ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time q s)) -
      ∫ z, h z ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
        X.data.basepoint s)

/-- `|Rm| ≤ η` on the parabolic ball `P(q, T; 10) ∩ {s ≤ T}`: on the time-`T` ball of radius
`10` about `q`, at the times `[T - 100, T]` (line 7241). -/
def WeakBckwdsDevCurvSmall (X : ClosedUnitRicciSource.{u} E) (q : X.data.M) (η : ℝ) : Prop :=
  ∀ s ∈ Icc (X.time - 100) X.time, ∀ z : X.data.M, weakBckwdsDevDist X X.time q z < 10 →
    Real.sqrt (normSq0S (X.data.S.base.metric s) z 4 (X.data.S.base.rm04 s z)) ≤ η

/-- `G` is a smooth local isometry of `(V, g)` into `ℝⁿ`. -/
def WeakBckwdsDevIsFlatChartOn {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (V : Set M) (G : M → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G V ∧
  ∀ x ∈ V, ∀ v w : TangentSpace (𝓡 n) x,
    @inner ℝ (EuclideanSpace ℝ (Fin n)) _
      (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G x v)
      (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G x w) = g.inner x v w

/-! ## The children -/

/-- **Child (0): a row-maximal cone limit** (Bamler III, lines 7186–7199, the `𝔽`-limit and
`Thm_limit_from_almost_cone`). Under the working assumption at `Δ = 2`, rows with
(i)–(v), at slices of age in `[1, 2]`, have a cone limit `L` whose static part is
row-maximal: Gaussian mass one, and row points at the slices with a curvature-radius floor
and a potential bound are eventually chart images of one compact subset of `L.Limit`.

*Why true.* The source's `𝔽`-limit has regular part `(M'∞ × ℝ^{n-2}) × ℝ₋`; its slice at
the limit age is the whole regular slice, which carries the full Gaussian mass
(`ν(𝒮_{t*}) = 0`) and contains the limit of every row sequence with a curvature-radius floor
and bounded potential (Theorem 9.31 of Paper II with the Gaussian bounds). This is the
property the producer already establishes: `RowMaximalStaticSliceStatementGen` gives a
row-maximal `L` (`rowMaximalStaticSliceGen_two_proved`), and
`HessianConeStructureStatementGen` gives a cone limit `C` with `C.toSplitStaticLimitGen = L`;
the proved closings only forget `IsRowMaximal`. -/
def WeakBckwdsDevPointedLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  WorkingAssumptionStatement.{u} E 2 →
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∃ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal

/-- **Child (1): Claim `Cl_x_p_i_existence`** (Bamler III, lines 7213–7238). For every `A`
there is `R` such that for large `i` some `x'ᵢ` has (a) `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R`,
(b) `d_{W₁}^{g_{tᵢ}}(ν_{xᵢ,Tᵢ; tᵢ}, ν_{x'ᵢ,Tᵢ; tᵢ}) ≥ A` and (c) `yᵢ(x'ᵢ, Tᵢ) = 0`.

*Why true.* The source's proof: `Sᵢ = {x' : d_{W₁}(ν_{xᵢ}, ν_{x'}) ≤ A + 1}` has
`|Sᵢ|_{Tᵢ} ≤ C(A)` (`P*`-volume bound, uniform for slice ages in `[1, 2]`) and contains
`B(x', Tᵢ, 1)` whenever `d_{W₁}(ν_{xᵢ}, ν_{x'}) ≤ A` (the `W₁` distance at `tᵢ` is at most
`d_{Tᵢ}`). If the claim failed frequently, (v) would place about `R²` disjoint unit balls
centred on `{yᵢ = 0} ∩ B(xᵢ, Tᵢ, R)` inside `Sᵢ` along a subsequence, contradicting the
volume bound for `R ≥ R(A)`. The slice ages enter only through the uniform volume bound. -/
def WeakBckwdsDevFarPointStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ A : ℝ, ∃ R : ℝ, ∀ᶠ i in atTop, ∃ q : (X i).data.M,
    weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint q ≤ R ∧
    WeakBckwdsDevKernelFar (X i) (t i) A q ∧ ∀ j, y i j (X i).time q = 0

/-- **Child (2): Claim `Cl_x_pp_no_expansion`** (Bamler III, lines 7240–7290). For a
row-maximal cone limit `L` there is `A₀` such that, for `A ≥ A₀` and points `x'ᵢ` as in
child (1), along a subsequence `ξ` of `L`'s indices: `x'ᵢ` are chart images of points
`zⱼ → x''∞`, with `x''∞` in the cone sector over some link point `θ₀`, and
`|Rm| → 0` on `P(x'ᵢ, Tᵢ; 10)`.

*Why true.* The source's proof: the bound `|y∞| ≤ C` (Poincaré), the variance bound and
`d_{W₁} ≥ A/2` give `z'∞` with `B(z'∞, A')` relatively compact and Euclidean; pseudolocality
gives `|Rm| ≤ ε'ᵢ` on `P(z'ᵢ, tᵢ; A'/2, |tᵢ - Tᵢ|)`, which contains `(x'ᵢ, Tᵢ)`, whence the
curvature bound on `P(x'ᵢ, Tᵢ; 10)` and a curvature-radius floor and a potential bound at
`(x'ᵢ, tᵢ)`. Row-maximality of `L` then writes `x'ᵢ` as chart images of a compact set, so a
subsequence converges to `x''∞ ∈ L.Limit`. Its potential is large (`≳ A²`) and its
coordinates bounded, so `x''∞` lies in the closure of the cone image at radius `> 0`,
hence (compact link, continuity of the cone off the vertex) in the cone image itself. -/
def WeakBckwdsDevNoExpansionStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
      x₀ ∈ L.sector θ₀ ∧ Tendsto z atTop (𝓝 x₀) ∧
      (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧
        L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
        WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η

/-- **Child (3): the charts develop near `x''∞`** (Bamler III, lines 7293–7296). If `x'ᵢ`
(at bounded time-`Tᵢ` distance from `xᵢ`) are chart images of `zⱼ → x₀` along `ξ`, with
`x₀` in the sector over `θ₀` and `|Rm| → 0` on `P(x'ᵢ, Tᵢ; 10)`, then every connected open
`V ∋ x₀` with compact closure inside the sector has a smooth local isometry into `ℝⁿ`.

*Why true.* The source: the flow of `∂_t` on the static limit is an isometry, so by
pseudolocality and the curvature bound the maps `w ↦ (ψ_{i,tᵢ}(w), Tᵢ)` on `V` stay in a
time-`Tᵢ` ball about `xᵢ` of bounded radius and, composed with the inverse charts of (v),
subconverge to an isometric embedding `V → ℝⁿ`. (A posteriori: the lemma gives `W∞ = 0`, the
static limit is `ℝⁿ`, and the limit of the charts of `L`, which stay at bounded distance
from the poles by the Gaussian test convergence, develops the whole sector.) -/
def WeakBckwdsDevChartsDevelopStatement (E : Type uE) [NormedAddCommGroup E]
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
    closure V ⊆ L.sector θ₀ →
    ∃ G : L.Limit → EuclideanSpace ℝ (Fin n), WeakBckwdsDevIsFlatChartOn L.metric V G

/-- **Child (4): gluing developments** (Bamler III, line 7297, "uniqueness of isometric
embeddings into `ℝⁿ` up to Euclidean motions"; pure geometry). On a Riemannian `n`-manifold,
if every connected open `V ∋ x₀` with compact closure inside a connected open set `S`
carries a smooth local isometry into `ℝⁿ`, then so does `S`.

*Why true.* Exhaust `S` by connected open `V₁ ⊆ V₂ ⊆ ⋯ ∋ x₀` with compact closures in `S`
(`S` is a connected open subset of a σ-compact manifold, hence path connected; thicken
paths from `x₀` to finitely many balls covering each compact). Normalize the development
`Gₖ` of `Vₖ` by a Euclidean motion so that `Gₖ(x₀) = 0` and `dGₖ(x₀) = T` for one fixed
linear isometry `T`. Two local isometries of a connected `n`-manifold into `ℝⁿ` with the
same `1`-jet at a point agree (locally `G' ∘ G⁻¹` is a local isometry of `ℝⁿ`, hence affine;
the agreement set is open and closed). So `Gₖ₊₁ = Gₖ` on `Vₖ`, and `F = Gₖ` on `Vₖ` is a
smooth local isometry on `S`. No simple connectivity is needed (module docstring). -/
def WeakBckwdsDevGlueStatement : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (S : Set M), IsOpen S → IsPreconnected S →
  ∀ x₀ ∈ S,
    (∀ V : Set M, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
      closure V ⊆ S → ∃ G : M → EuclideanSpace ℝ (Fin n), WeakBckwdsDevIsFlatChartOn g V G) →
    ∃ F : M → EuclideanSpace ℝ (Fin n), WeakBckwdsDevIsFlatChartOn g S F

/-- **Child (5): the cone sector is open** (implicit at Bamler III, line 7297).

*Why true.* Components of the link (a manifold, hence locally connected) are open, so
`{p | p.1 ∈ N₀, 0 < r}` is open in `N × ℝ × ℝ^{n-2}`. In link charts the cone map is smooth
for `r > 0` (`cone_smooth`) and its differential is isometric for
`dr² + r² g^N + |dy|²` (`cone_isometry`), which is nondegenerate for `r > 0`; the dimensions
agree (`1 + 1 + (n - 2) = n`), so by the inverse function theorem the cone map is open on
`{r > 0}`, and the sector is the image of an open set. -/
def WeakBckwdsDevSectorOpenStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitConeLimitGen n (n - 2) 1 X y t) (θ₀ : L.Link),
  IsOpen (L.sector θ₀)

/-! ## Connectedness of the sector -/

/-- The cone sector is preconnected: the image of `N₀ × (0, ∞) × ℝ^k` under the cone map,
which is continuous off the vertex. -/
theorem SplitConeLimitGen.isPreconnected_sector {n k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitConeLimitGen n k 1 X y t) (θ₀ : L.Link) :
    IsPreconnected (L.sector θ₀) := by
  have hset : {p : L.Link × ℝ × EuclideanSpace ℝ (Fin k) | p.1 ∈ connectedComponent θ₀ ∧
      0 < p.2.1} = connectedComponent θ₀ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) := by
    ext p
    simp
  have hpc : IsPreconnected {p : L.Link × ℝ × EuclideanSpace ℝ (Fin k) |
      p.1 ∈ connectedComponent θ₀ ∧ 0 < p.2.1} := by
    rw [hset]
    exact isPreconnected_connectedComponent.prod (isPreconnected_Ioi.prod isPreconnected_univ)
  exact hpc.image _ (L.cone_continuousOn.mono fun p hp => hp.2)

/-! ## The closure -/

/-- **`WeakBckwdsFlatDevelopmentWAStatement` over children (0)–(5).** Take the row-maximal
cone limit `L` (0), the threshold `A₀` of (2) for `L`, far points at `A₀` (1), their limit
`x₀` in a sector (2), developments of the connected relatively compact neighbourhoods of
`x₀` in the sector (3), and glue them over the open (5), connected sector (4). -/
theorem weakBckwdsFlatDevelopmentWA_of_children
    (h0 : WeakBckwdsDevPointedLimitStatement.{u} E)
    (h1 : WeakBckwdsDevFarPointStatement.{u} E)
    (h2 : WeakBckwdsDevNoExpansionStatement.{u} E)
    (h3 : WeakBckwdsDevChartsDevelopStatement.{u} E)
    (h4 : WeakBckwdsDevGlueStatement.{u})
    (h5 : WeakBckwdsDevSectorOpenStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E := by
  intro hWA n hdim h2n Y X D ε y U ψ hrows t ht
  obtain ⟨L, hL⟩ := h0 hWA n hdim h2n Y X D ε y U ψ hrows t ht
  obtain ⟨A₀, hA₀⟩ := h2 n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨R, hR⟩ := h1 n hdim h2n Y X D ε y U ψ hrows t ht A₀
  classical
  let P : ∀ i, (X i).data.M → Prop := fun i q =>
    weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint q ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A₀ q ∧ ∀ j, y i j (X i).time q = 0
  let x' : ∀ i, (X i).data.M := fun i =>
    if h : ∃ q, P i q then h.choose else (X i).data.basepoint
  have hx' : ∀ᶠ i in atTop, P i (x' i) := by
    filter_upwards [hR] with i hi
    change P i (if h : ∃ q, P i q then h.choose else (X i).data.basepoint)
    split
    · next h => exact h.choose_spec
    · next h => exact absurd hi h
  obtain ⟨ξ, hξ, θ₀, x₀, z, hsec, hz, hch, hcurv⟩ := hA₀ A₀ le_rfl R x' hx'
  have hdist : ∀ᶠ i in atTop,
      weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R :=
    hx'.mono fun _ h => h.1
  have hloc := h3 n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch
    hcurv
  obtain ⟨F, hF⟩ := h4 n L.Limit L.metric (L.sector θ₀) (h5 n h2n X y t L θ₀)
    (L.isPreconnected_sector θ₀) x₀ hsec hloc
  exact ⟨L, θ₀, F, hF⟩

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoCone

/-! # `Lem_weak_bckwds_pseudo`: the produced cone limit route

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`
(lines 7183–7300). `WeakBckwdsLinkLengthStatement` asks for `vol N ≥ 2π` for an
*arbitrary* `L : SplitConeLimitGen n (n - 2) 1 X y t`. No field of that structure ties `L`
to the canonical `𝔽`-limit of the source (there is no basepoint field and no field saying
that `L.Limit` is the whole regular part), so the source argument does not apply to an
arbitrary `L`. This file follows the source instead: the source *produces* its limit.

* `WeakBckwdsRowHyps`: hypotheses (i)–(v) on rows posed at their own `(time, basepoint)`,
  bundled; `WeakBckwdsRowHyps.comp` passes them to reindexings tending to infinity.
* `WeakBckwdsLinkLengthProducedStatement` (child): such rows, at slices of age in `[1, 2]`,
  have *some* cone limit `L'` with `vol (L'.Link) ≥ 2π`.
* `weakBckwdsConeEntropyNonneg_of_produced`: the frozen
  `WeakBckwdsConeEntropyNonnegStatement` (for every `L`) follows. Given `L`, restrict the
  rows to `L.subsequence`, take `L'` on the restricted rows; `L'.entropy = L.entropy` as
  both are limits of the same row entropies along nested subsequences; then
  `2π ≤ vol L'.Link ≤ 2π e^{L'.entropy}` (`SplitConeLimitGen.linkVolume_le`).
* `lemWeakBckwdsPseudo_of_produced`: the lemma over the working assumption, the cone
  engine and the produced child.

The produced child is then closed over two smaller children:

* `WeakBckwdsFlatDevelopmentStatement` (analytic, lines 7206–7298): some cone limit `L'`
  of such rows has a link component `N₀ ∋ θ₀` and a map `F : L'.Limit → ℝⁿ` that is a
  smooth local isometry on the cone sector `C(N₀) × ℝ^{n-2}` (`IsFlatDevelopment`).
  In the source, `F` is the limit of the slice charts `ψ_{i,t*}` viewed in the time-`Tᵢ`
  slices (Claims `Cl_x_p_i_existence`, `Cl_x_pp_no_expansion`, Perelman pseudolocality,
  hypothesis (v)); the source even gets an isometric embedding.
* `FlatConeDevelopmentLinkLengthStatement` (geometric, line 7299): a link component of a
  flat cone `C(N₀) × ℝ^k` that develops locally isometrically into `ℝ^{k+2}` has length at
  least `2π` (holonomy of the flat cone around its axis is rotation by `length N₀`, so
  `length N₀ ∈ 2πℤ_{>0}`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The row hypotheses, bundled -/

/-- Hypotheses (i)–(v) of `Lem_weak_bckwds_pseudo` on rows posed at their own
`(time, basepoint)`, exactly as in `WeakBckwdsConeEntropyNonnegStatement`. -/
structure WeakBckwdsRowHyps (n : ℕ) (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (D ε : ℕ → ℝ) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M) : Prop where
  window_tendsto : Tendsto D atTop atTop
  tolerance_pos : ∀ i, 0 < ε i
  tolerance_tendsto : Tendsto ε atTop (𝓝 0)
  regular : ∀ i, Icc (X i).kernelStart (X i).time ⊆ (X i).domain.regular
  kernel_start : ∀ i, (X i).kernelStart ≤ (X i).time - D i
  smooth : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc ((X i).time - D i) (X i).time ×ˢ univ)
  heat : ∀ i j, ∀ s ∈ Icc ((X i).time - D i) (X i).time, ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc ((X i).time - D i) (X i).time) s
  entropy : ∀ i, -Y ≤ (X i).entropy
  selfsimilar : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (ε i) 1
    (X i).data.basepoint
  static : ∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (X i).time (ε i) 1
    (X i).data.basepoint
  split : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (X i).time (ε i) 1
    (X i).data.basepoint (y i)
  charts : EuclideanChartsConverge X n (fun i => (X i).time) (fun i => (X i).data.basepoint)
    U ψ
  coordinates : SplitCoordinatesConverge X n (fun i => (X i).time) ψ y

/-- **The row hypotheses pass to reindexings tending to infinity.** -/
theorem WeakBckwdsRowHyps.comp {n : ℕ} {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {D ε : ℕ → ℝ} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    WeakBckwdsRowHyps n Y (fun i => X (σ i)) (fun i => D (σ i)) (fun i => ε (σ i))
      (fun i => y (σ i)) (fun i => U (σ i)) (fun i => ψ (σ i)) where
  window_tendsto := h.window_tendsto.comp hσ
  tolerance_pos i := h.tolerance_pos (σ i)
  tolerance_tendsto := h.tolerance_tendsto.comp hσ
  regular i := h.regular (σ i)
  kernel_start i := h.kernel_start (σ i)
  smooth i j := h.smooth (σ i) j
  heat i j := h.heat (σ i) j
  entropy i := h.entropy (σ i)
  selfsimilar i := h.selfsimilar (σ i)
  static i := h.static (σ i)
  split i := h.split (σ i)
  charts := h.charts.comp hσ
  coordinates := h.coordinates.comp hσ

/-- The slices `t i` of age in `[1, 2]` eventually lie in the kernel slabs. -/
theorem WeakBckwdsRowHyps.eventually_slice {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) :
    ∀ᶠ i in atTop, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time := by
  filter_upwards [h.window_tendsto.eventually_ge_atTop 2] with i hi
  have h1 := (ht i).1
  have h2 := (ht i).2
  have h3 := h.kernel_start i
  constructor <;> linarith

/-! ## The produced child and the frozen entropy statement -/

/-- **Child: rows satisfying (i)–(v) have a cone limit whose link has length at least
`2π`** (Bamler III, `Lem_weak_bckwds_pseudo`, proof lines 7183–7300). Unlike
`WeakBckwdsLinkLengthStatement`, the cone limit is produced, as the source's `𝔽`-limit is.

*Why true.* The source's `𝔽`-limit (lines 7186–7199), with its regular part split as
`(M'∞ × ℝ^{n-2}) × ℝ₋`, realises a `SplitConeLimitGen` at the given slices (the limit is
static, so its slices are isometric along `∂_t`); for it, lines 7206–7300 show that the
component of the regular slice through `x''∞` embeds isometrically into `ℝⁿ`, whence the
link contains a circle of length `2π`. -/
def WeakBckwdsLinkLengthProducedStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∃ L : SplitConeLimitGen n (n - 2) 1 X y t,
    letI : MeasurableSpace L.Link := borel L.Link
    ENNReal.ofReal (2 * Real.pi) ≤ riemannianVolumeMeasure (𝓡 1) L.Link L.linkMetric univ

/-- **`WeakBckwdsConeEntropyNonnegStatement` (every cone limit) over the produced child.**
Restrict to `L.subsequence`, produce `L'` there; `L'.entropy = L.entropy`, and
`2π ≤ vol L'.Link ≤ 2π e^{L'.entropy}`. -/
theorem weakBckwdsConeEntropyNonneg_of_produced
    (hP : WeakBckwdsLinkLengthProducedStatement.{u} E) :
    WeakBckwdsConeEntropyNonnegStatement.{u} E := by
  intro n hdim h2 Y X D ε y U ψ hD hεpos hε hreg hks hysm hyheat hent hss hst hsplit hv hsc
    t ht L
  have hrows : WeakBckwdsRowHyps n Y X D ε y U ψ :=
    ⟨hD, hεpos, hε, hreg, hks, hysm, hyheat, hent, hss, hst, hsplit, hv, hsc⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  obtain ⟨L', hlo⟩ := hP n hdim h2 Y (fun i => X (L.subsequence i))
    (fun i => D (L.subsequence i)) (fun i => ε (L.subsequence i))
    (fun i => y (L.subsequence i)) (fun i => U (L.subsequence i))
    (fun i => ψ (L.subsequence i)) (hrows.comp hσ) (fun i => t (L.subsequence i))
    (fun i => ht (L.subsequence i))
  have heq : L'.entropy = L.entropy :=
    tendsto_nhds_unique L'.entropy_converges
      (L.entropy_converges.comp L'.strictMono.tendsto_atTop)
  have hslice := (hrows.comp hσ).eventually_slice (fun i => ht (L.subsequence i))
  have hup := L'.linkVolume_le (by omega) hslice
  have h := ENNReal.ofReal_le_ofReal_iff (by positivity) |>.1 (hlo.trans hup)
  have hexp : 1 ≤ Real.exp L'.entropy := by
    have hpi := Real.pi_pos
    nlinarith
  rw [← heq]
  exact Real.one_le_exp_iff.1 hexp

/-- **Bamler III, `Lem_weak_bckwds_pseudo`, over the working assumption at `Δ = 2`, the
cone-limit engine and the produced link-length child.** -/
theorem lemWeakBckwdsPseudo_of_produced (hWA : WorkingAssumptionStatement.{u} E 2)
    (hCone : ∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2)
    (hP : WeakBckwdsLinkLengthProducedStatement.{u} E) :
    LemWeakBckwdsPseudoStatement.{u} E :=
  lemWeakBckwdsPseudo_of_children hWA hCone (weakBckwdsConeEntropyNonneg_of_produced hP)

/-! ## The produced child over a flat development and the holonomy fact -/

namespace SplitConeLimitGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The cone sector over the link component of `θ₀`: `cone (C(N₀) × ℝ^k)`, vertex
excluded. -/
def sector (L : SplitConeLimitGen n k 1 X y t) (θ₀ : L.Link) : Set L.Limit :=
  L.cone '' {p | p.1 ∈ connectedComponent θ₀ ∧ 0 < p.2.1}

/-- `F : L.Limit → ℝⁿ` is a smooth local isometry on the cone sector over the link
component of `θ₀` (a flat development of that sector). -/
def IsFlatDevelopment (L : SplitConeLimitGen n k 1 X y t) (θ₀ : L.Link)
    (F : L.Limit → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ F (L.sector θ₀) ∧
  ∀ x ∈ L.sector θ₀, ∀ v w : TangentSpace (𝓡 n) x,
    @inner ℝ (EuclideanSpace ℝ (Fin n)) _
      (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x v)
      (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x w) = L.metric.inner x v w

end SplitConeLimitGen

/-- **Child (geometric): a link component of a flat cone that develops into `ℝ^{k+2}` has
length at least `2π`** (Bamler III, line 7299).

*Why true.* The component `N₀` is a circle of length `ℓ > 0`; by `cone_isometry` the sector
is `C(S¹_ℓ) × ℝ^k` minus the axis with `dr² + r² dθ² + |dy|²`. A local isometry of a
connected flat `n`-manifold into `ℝⁿ` is determined up to a rigid motion by its value on
the universal cover, where it is the standard development
`(θ, r, y) ↦ (r cos θ, r sin θ, y)`; well-definedness on the circle forces
`ℓ ∈ 2πℤ_{>0}`. -/
def FlatConeDevelopmentLinkLengthStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (n k : ℕ), n = k + 2 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitConeLimitGen n k 1 X y t) (θ₀ : L.Link)
    (F : L.Limit → EuclideanSpace ℝ (Fin n)),
  L.IsFlatDevelopment θ₀ F →
    letI : MeasurableSpace L.Link := borel L.Link
    ENNReal.ofReal (2 * Real.pi) ≤
      riemannianVolumeMeasure (𝓡 1) L.Link L.linkMetric (connectedComponent θ₀)

/-- **Child (analytic): rows satisfying (i)–(v) have a cone limit with a flat development
of a link sector** (Bamler III, lines 7183–7298).

*Why true.* Take the source's `𝔽`-limit as the cone limit, and `θ₀` with `x''∞` (Claim
`Cl_x_pp_no_expansion`, transported along `∂_t` to the slice) in its sector. The source
shows that the charts, viewed in the time-`Tᵢ` slices and composed with the charts `ψᵢ`
of (v), converge on every relatively compact connected neighbourhood of `x''∞` to an
isometric embedding into `ℝⁿ`; by uniqueness of isometric maps into `ℝⁿ` up to rigid
motions these glue over the component, which contains the sector. -/
def WeakBckwdsFlatDevelopmentStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∃ (L : SplitConeLimitGen n (n - 2) 1 X y t) (θ₀ : L.Link)
    (F : L.Limit → EuclideanSpace ℝ (Fin n)), L.IsFlatDevelopment θ₀ F

/-- **The produced child over the flat development and the holonomy fact.** -/
theorem weakBckwdsLinkLengthProduced_of_development
    (hDev : WeakBckwdsFlatDevelopmentStatement.{u} E)
    (hHol : FlatConeDevelopmentLinkLengthStatement.{u} E) :
    WeakBckwdsLinkLengthProducedStatement.{u} E := by
  intro n hdim h2 Y X D ε y U ψ hrows t ht
  obtain ⟨L, θ₀, F, hF⟩ := hDev n hdim h2 Y X D ε y U ψ hrows t ht
  refine ⟨L, ?_⟩
  let : MeasurableSpace L.Link := borel L.Link
  exact (hHol n (n - 2) (by omega) X y t L θ₀ F hF).trans (measure_mono (subset_univ _))

/-- **Bamler III, `Lem_weak_bckwds_pseudo`, over the working assumption, the cone engine,
the flat development and the holonomy fact.** -/
theorem lemWeakBckwdsPseudo_of_development (hWA : WorkingAssumptionStatement.{u} E 2)
    (hCone : ∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2)
    (hDev : WeakBckwdsFlatDevelopmentStatement.{u} E)
    (hHol : FlatConeDevelopmentLinkLengthStatement.{u} E) :
    LemWeakBckwdsPseudoStatement.{u} E :=
  lemWeakBckwdsPseudo_of_produced hWA hCone
    (weakBckwdsLinkLengthProduced_of_development hDev hHol)

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngineCone

/-! # The cone-limit engine in dimension `n` (statement)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem
`Thm_limit_from_almost_cone` (Theorem 15.80, lines 5742–5777, proof lines 5779–5856):
for `(k, εᵢ, r)`-split, static and selfsimilar points, if `Δ ≥ 3` or `k = n - Δ`, the
regular part of the limit is `(M'∞ × ℝ^k) × ℝ₋`, and `{q∞ > 0} ⊂ M'∞` is a cone over a
smooth link `(N^{n-k-1}, g^N)`; for `k = n - Δ` the link is compact (line 5776).

The existing `SplitStaticLimit` and `SplitConeLimit` (`ConeLimitEngine`,
`ConeLimitEngineCone`) are hard-wired to dimension four. This file restates them in
dimension `n`, field by field:

* `SplitStaticLimitGen n k`: the model `𝓡 4` becomes `𝓡 n`, the Gaussian normalization
  `(4πτ)^{-2}` becomes `(4πτ)^{-n/2}` (`heatNormalizationGen`, a real power), and the
  local splitting factor `ℝ^{4-k}` becomes `ℝ^{n-k}`;
* `SplitConeLimitGen n k m`: the link is an `m`-manifold with `m + k = n - 1` in the
  producer; the sectional-curvature-one condition is already dimension generic and is
  kept verbatim; the cone density is `max r 0 ^ m (4πτ)^{-n/2} e^{-W-(r²+|y|²)/(4τ)}`;
  the orientation field takes orientations of the rows as `n`-manifolds (in place of
  `4`) to an orientation of the link as an `m`-manifold.

`SplitStaticRows`, `IsAlmostSelfsimilar`, `ClosedUnitRicciSource` and
`WorkingAssumptionStatement` are dimension generic already (the dimension enters only
through `Module.finrank ℝ E`), so they are reused.

**Faithfulness at `n = 4`.** `splitConeLimitStatementGen_four_iff` proves
`SplitConeLimitStatementGen E 4 k m Δ ↔ SplitConeLimitStatement E k m Δ`, through the
structure conversions `SplitConeLimitGen.toFour` and `SplitConeLimit.toGen`.

**Caveat (mirrored, not added).** Like `SplitConeLimitStatement`, the statement carries
no hypothesis `k + Δ = n`; the source only gives a compact link when `k = n - Δ`
(line 5776). The consumers use `(k, m, Δ) = (n - 2, 1, 2)` and `(n - 3, 2, 3)`, both with
`k + Δ = n` for `n ≥ 3`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The Gaussian normalization `(4πτ)^{-n/2}` in dimension `n` (Bamler III,
`RF-30-arxiv-2.tex`, the conjugate heat kernel normalization used in
`Thm_limit_from_almost_cone`, lines 5742–5777), as a real power. -/
def heatNormalizationGen (n : ℕ) (τ : ℝ) : ℝ :=
  (4 * Real.pi * τ)⁻¹ ^ ((n : ℝ) / 2)

/-- In dimension four the normalization is `(4πτ)^{-2}`. -/
theorem heatNormalizationGen_four (τ : ℝ) :
    heatNormalizationGen 4 τ = (4 * Real.pi * τ)⁻¹ ^ 2 := by
  unfold heatNormalizationGen
  rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The density of the Gaussian cone measure on `N × ℝ × ℝ^k` at `(r, y)` in dimension
`n`: `max r 0 ^ m (4πτ)^{-n/2} e^{-W - (r² + |y|²)/(4τ)}` (Bamler III,
`RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`, lines 5742–5777). -/
def splitConeDensityGen (n m k : ℕ) (W τ r : ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  max r 0 ^ m * heatNormalizationGen n τ *
    Real.exp (-W - (r ^ 2 + ‖y‖ ^ 2) / (4 * τ))

/-- In dimension four the cone density is `splitConeDensity`. -/
theorem splitConeDensityGen_four (m k : ℕ) (W τ r : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    splitConeDensityGen 4 m k W τ r y = splitConeDensity m k W τ r y := by
  simp only [splitConeDensityGen, splitConeDensity, heatNormalizationGen_four]

/-- The static split limit of rows at slices `t i` in dimension `n` (Bamler III,
`RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`, lines 5742–5777, first part of the
proof, lines 5779–5800). Field-for-field `SplitStaticLimit` with `𝓡 4` replaced by
`𝓡 n`, `(4πτ)^{-2}` by `(4πτ)^{-n/2}` and the local factor `ℝ^{4-k}` by `ℝ^{n-k}`. -/
structure SplitStaticLimitGen (n k : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (t : ℕ → ℝ) where
  /-- The selected subsequence. -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- The limit `W∞` of the row entropies. -/
  entropy : ℝ
  /-- The limit is tied to the given rows. -/
  entropy_converges : Tendsto (fun i => (X (subsequence i)).entropy) atTop (𝓝 entropy)
  /-- The limit age of the slices. -/
  age : ℝ
  /-- The age is positive. -/
  age_pos : 0 < age
  /-- The slice ages converge. -/
  age_converges : Tendsto (fun i => (X (subsequence i)).time - t (subsequence i)) atTop
    (𝓝 age)
  /-- The regular part of the limit slice. -/
  Limit : Type u
  [topology : TopologicalSpace Limit]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
  [smooth : IsManifold (𝓡 n) ∞ Limit]
  [t2 : T2Space Limit]
  [sigmaCompact : SigmaCompactSpace Limit]
  /-- The static limit metric. -/
  metric : SmoothRiemannianMetric (𝓡 n) Limit
  /-- The limit potential `f∞` on the slice. -/
  potential : Limit → ℝ
  /-- The limit splitting coordinates. -/
  coordinate : Fin k → Limit → ℝ
  /-- The limit potential is smooth. -/
  potential_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ potential
  /-- The limit coordinates are smooth. -/
  coordinate_smooth : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coordinate a)
  /-- The open chart domains. -/
  domain : ℕ → Set Limit
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust the limit. -/
  exhausts : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows (time is carried along). -/
  chart : ∀ i, Limit → (X (subsequence i)).data.M
  /-- The charts are smooth on their domains. -/
  chart_smooth : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  /-- On its domain each chart is a measurable embedding. -/
  chart_embedding : ∀ i, letI : MeasurableSpace Limit := borel Limit
    MeasurableEmbedding ((domain i).domRestrict (chart i))
  /-- Parabolic smooth convergence of the pulled back row metrics to the static limit
  metric, uniformly in a time window around the slices. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (subsequence i)).data.S.base.metric
          (t (subsequence i)) (chart i) c)
        (limitMetricCoord metric c)
  /-- Smooth convergence of the potentials on the slice. -/
  potential_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
    MapCInfConvergenceOnCompacts c.target
      (fun i z => kernelPotential (X (subsequence i)).data.S.base.metric
        (X (subsequence i)).kernel (t (subsequence i)) (X (subsequence i)).time
        (X (subsequence i)).data.basepoint (chart i (c.symm z)))
      (fun z => potential (c.symm z))
  /-- Smooth convergence of the splitting coordinates on the slice. -/
  coordinate_converges : ∀ a : Fin k, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
    MapCInfConvergenceOnCompacts c.target
      (fun i z => y (subsequence i) a (t (subsequence i)) (chart i (c.symm z)))
      (fun z => coordinate a (c.symm z))
  /-- Compact-test convergence of the actual row conjugate measures on the slice, to
  `(4πτ∞)^{-n/2} e^{-f∞} dg∞`. -/
  tests : ∀ h : CompactlySupportedContinuousMap Limit ℝ, 0 ≤ h → (∀ x, h x ≤ 1) →
    letI : MeasurableSpace Limit := borel Limit
    Tendsto (fun i => ∫ x, h x ∂(Measure.map Subtype.val
      ((conjugateKernelMeasure (X (subsequence i)).data.S.base.metric
        (X (subsequence i)).kernel (X (subsequence i)).time
        (X (subsequence i)).data.basepoint (t (subsequence i))).comap
          ((domain i).domRestrict (chart i))))) atTop
      (𝓝 (∫ x, h x ∂((riemannianVolumeMeasure (𝓡 n) Limit metric).withDensity
        fun x => ENNReal.ofReal (heatNormalizationGen n age * Real.exp (-potential x)))))
  /-- The static limit is Ricci flat. -/
  ricci_flat : ∀ x : Limit, metricRicciAt metric x = 0
  /-- Local isometric splitting off `ℝ^k` along the limit coordinates. -/
  local_split : ∀ x : Limit, ∃ V : Set (EuclideanSpace ℝ (Fin (n - k)) ×
      EuclideanSpace ℝ (Fin k)), IsOpen V ∧
    ∃ ψ : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k) → Limit,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n) ∞
        ψ V ∧ InjOn ψ V ∧ IsOpen (ψ '' V) ∧ x ∈ ψ '' V ∧
      (∀ z ∈ V, Function.Injective (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n) ψ z)) ∧
      (∀ z ∈ V, ∀ a, coordinate a (ψ z) = z.2 a) ∧
      (∀ z ∈ V, ∀ v w : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, v.2))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (v.1, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, w.2)) = 0) ∧
      (∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 →
        ∀ v w : EuclideanSpace ℝ (Fin (n - k)),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (w, 0)) =
          metric.inner (ψ z')
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z' (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z' (w, 0)))

attribute [instance] SplitStaticLimitGen.topology SplitStaticLimitGen.charts
  SplitStaticLimitGen.smooth SplitStaticLimitGen.t2 SplitStaticLimitGen.sigmaCompact

/-- The cone layer E3 over the core static split limit in dimension `n`, with link
dimension `m` (`m + k = n - 1` in the producer) (Bamler III, `RF-30-arxiv-2.tex`,
`Thm_limit_from_almost_cone`, lines 5742–5777: the link is `N^{n-k-1}`). Field-for-field
`SplitConeLimit`; the target model is `𝓡 n`, the cone density uses `(4πτ)^{-n/2}`, the
link-curvature condition (sectional curvature one) is unchanged, and the orientation
field takes orientations of the rows as `n`-manifolds. -/
structure SplitConeLimitGen (n k m : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (t : ℕ → ℝ)
    extends SplitStaticLimitGen n k X y t where
  /-- The link. -/
  Link : Type u
  [linkTopology : TopologicalSpace Link]
  [linkCharts : ChartedSpace (EuclideanSpace ℝ (Fin m)) Link]
  [linkSmooth : IsManifold (𝓡 m) ∞ Link]
  [linkT2 : T2Space Link]
  [linkCompact : CompactSpace Link]
  /-- The link metric. -/
  linkMetric : SmoothRiemannianMetric (𝓡 m) Link
  /-- The link is nonempty. -/
  link_nonempty : Nonempty Link
  /-- The link has sectional curvature one. -/
  link_curvature : ∀ x : Link, ∀ V W : TangentSpace (𝓡 m) x,
    metricRm04StandardAt linkMetric x V W W V =
      linkMetric.inner x V V * linkMetric.inner x W W -
        linkMetric.inner x V W * linkMetric.inner x V W
  /-- Orientations of the rows (as `n`-manifolds) orient the link. -/
  link_orientation : (∀ i, ManifoldOrientation 𝓘(ℝ, E) (X i).data.M n) →
    ManifoldOrientation (𝓡 m) Link m
  /-- The cone map. -/
  cone : Link × ℝ × EuclideanSpace ℝ (Fin k) → Limit
  /-- The cone map is injective off the vertex. -/
  cone_injOn : InjOn cone {p | 0 < p.2.1}
  /-- Its image is open. -/
  cone_isOpen : IsOpen (cone '' {p | 0 < p.2.1})
  /-- The cone map is continuous off the vertex. -/
  cone_continuousOn : ContinuousOn cone {p | 0 < p.2.1}
  /-- The limit potential on the cone. -/
  cone_potential : ∀ p : Link × ℝ × EuclideanSpace ℝ (Fin k), 0 < p.2.1 →
    potential (cone p) = entropy + (p.2.1 ^ 2 + ‖p.2.2‖ ^ 2) / (4 * age)
  /-- The limit coordinates on the cone. -/
  cone_coordinate : ∀ p : Link × ℝ × EuclideanSpace ℝ (Fin k), 0 < p.2.1 →
    ∀ a, coordinate a (cone p) = p.2.2 a
  /-- In every link chart the cone map is smooth off the vertex. -/
  cone_smooth : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) Link,
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 n) ∞
      (fun z => cone (c.symm z.1, z.2.1, z.2.2)) (c.target ×ˢ (Ioi 0 ×ˢ univ))
  /-- In every link chart the cone map is isometric for `dr² + r² g^N + |dy|²`. -/
  cone_isometry : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) Link,
    ∀ z ∈ c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin k)))),
    ∀ v w : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k),
      metric.inner (cone (c.symm z.1, z.2.1, z.2.2))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 n)
            (fun z => cone (c.symm z.1, z.2.1, z.2.2)) z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 n)
            (fun z => cone (c.symm z.1, z.2.1, z.2.2)) z w) =
        v.2.1 * w.2.1 + z.2.1 ^ 2 * linkMetric.inner (c.symm z.1)
            (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 v.1)
            (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 w.1) +
          inner ℝ v.2.2 w.2.2
  /-- The pushed forward Gaussian cone measure is the limit Gaussian measure on
  the image of the cone map. -/
  cone_measure :
    letI : MeasurableSpace Link := borel Link
    letI : MeasurableSpace Limit := borel Limit
    Measure.map cone ((((riemannianVolumeMeasure (𝓡 m) Link linkMetric).prod
        (volume.prod volume)).withDensity
          fun p => ENNReal.ofReal
            (splitConeDensityGen n m k entropy age p.2.1 p.2.2)).restrict {p | 0 < p.2.1}) =
      (((riemannianVolumeMeasure (𝓡 n) Limit metric).withDensity
        fun x => ENNReal.ofReal (heatNormalizationGen n age * Real.exp (-potential x)))).restrict
          (cone '' {p | 0 < p.2.1})

attribute [instance] SplitConeLimitGen.linkTopology SplitConeLimitGen.linkCharts
  SplitConeLimitGen.linkSmooth SplitConeLimitGen.linkT2 SplitConeLimitGen.linkCompact

/-- **E3 producer in dimension `n`** (`Thm_limit_from_almost_cone`, Bamler III,
`RF-30-arxiv-2.tex`, lines 5742–5777, proof lines 5779–5856). Split static, selfsimilar
rows on an `n`-dimensional model and slices of age in `[1, 2]` have a cone limit with an
`m`-dimensional link, `m + k = n - 1`, given the working assumption at `Δ`. Mirrors
`SplitConeLimitStatement` (no hypothesis `k + Δ = n`; see the module docstring). -/
def SplitConeLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k m Δ : ℕ) : Prop :=
  Module.finrank ℝ E = n → m + k = n - 1 → WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ),
  SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    Nonempty (SplitConeLimitGen n k m X y t)

/-! ## Faithfulness at `n = 4` -/

section Four
variable {k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- A four-dimensional general static limit is a `SplitStaticLimit`. -/
def SplitStaticLimitGen.toFour (h : SplitStaticLimitGen 4 k X y t) :
    SplitStaticLimit k X y t where
  __ := h
  tests φ h0 h1 := by simpa only [heatNormalizationGen_four] using h.tests φ h0 h1

/-- A `SplitStaticLimit` is a four-dimensional general static limit. -/
def SplitStaticLimit.toGen (h : SplitStaticLimit k X y t) :
    SplitStaticLimitGen 4 k X y t where
  __ := h
  tests φ h0 h1 := by simpa only [heatNormalizationGen_four] using h.tests φ h0 h1

/-- A four-dimensional general cone limit is a `SplitConeLimit`. -/
def SplitConeLimitGen.toFour (h : SplitConeLimitGen 4 k m X y t) :
    SplitConeLimit k m X y t where
  __ := h
  tests φ h0 h1 := by simpa only [heatNormalizationGen_four] using h.tests φ h0 h1
  cone_measure := by
    simpa only [heatNormalizationGen_four, splitConeDensityGen_four] using h.cone_measure

/-- A `SplitConeLimit` is a four-dimensional general cone limit. -/
def SplitConeLimit.toGen (h : SplitConeLimit k m X y t) :
    SplitConeLimitGen 4 k m X y t where
  __ := h
  tests φ h0 h1 := by simpa only [heatNormalizationGen_four] using h.tests φ h0 h1
  cone_measure := by
    simpa only [heatNormalizationGen_four, splitConeDensityGen_four] using h.cone_measure

end Four

/-- **Compatibility at `n = 4`.** The dimension-`n` engine statement at `n = 4` is the
four-dimensional engine statement `SplitConeLimitStatement`. -/
theorem splitConeLimitStatementGen_four_iff (k m Δ : ℕ) :
    SplitConeLimitStatementGen.{u} E 4 k m Δ ↔ SplitConeLimitStatement.{u} E k m Δ := by
  constructor
  · intro h hdim hmk hW A X δ y hrows hself t hage
    exact (h hdim (by omega) hW A X δ y hrows hself t hage).map SplitConeLimitGen.toFour
  · intro h hdim hmk hW A X δ y hrows hself t hage
    exact (h hdim (by omega) hW A X δ y hrows hself t hage).map SplitConeLimit.toGen

/-- The direction used by consumers: the dimension-`n` statement at `n = 4` gives
`SplitConeLimitStatement`. -/
theorem splitConeLimitStatement_of_gen_four {k m Δ : ℕ}
    (h : SplitConeLimitStatementGen.{u} E 4 k m Δ) : SplitConeLimitStatement.{u} E k m Δ :=
  (splitConeLimitStatementGen_four_iff k m Δ).mp h

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngine

/-! # The shared cone-limit engine: the cone layer E3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem
`Thm_limit_from_almost_cone` (line 5742). If, in addition, the rows are
selfsimilar, then under `Aspt_working_ass` with `Δ ≥ 3` or `k = n - Δ` the static
split limit contains the cone `C(N) × ℝ^k` over a smooth compact link
`(N^{3-k}, g^N)` with `f∞ = W∞ + (r² + |y∞|²)/(4τ∞)`.

The layer is stated over the unpointed core `SplitStaticLimit` of E2′, with
* the link: a nonempty compact smooth `m`-manifold of sectional curvature
  one (in dimension one the condition is automatic; in dimension two it says
  the three-dimensional cone is flat);
* the cone map `Link × (0, ∞) × ℝ^k → Limit`, injective with open image,
  smooth and isometric for `dr² + r² g^N + |dy|²` in every link chart, carrying
  `r² + |y|²` and `y` to the limit potential and coordinates;
* the Gaussian cone measure `r^{3-k} (4πτ)^{-2} e^{-W-(r²+|y|²)/(4τ)}` pushed
  forward by the cone map is the limit Gaussian measure on its image (this
  follows from the isometry, and is recorded for the consumers);
* an orientation of the link from orientations of the rows.

The producer takes `WorkingAssumptionStatement Δ` as a named hypothesis: the
consumers use `Δ = 3` for `k = 1` (source line 6034) and `Δ = 2` for `k = 2`
(source line 5873, `k = n - Δ`).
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

/-- The density of the Gaussian cone measure on `N × ℝ × ℝ^k` at `(r, y)`:
`max r 0 ^ m (4πτ)^{-2} e^{-W - (r² + |y|²)/(4τ)}`. -/
def splitConeDensity (m k : ℕ) (W τ r : ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  max r 0 ^ m * (4 * Real.pi * τ)⁻¹ ^ 2 *
    Real.exp (-W - (r ^ 2 + ‖y‖ ^ 2) / (4 * τ))

/-- The cone layer E3 over the core static split limit, with link dimension `m`
(`m + k = 3` in the producer). -/
structure SplitConeLimit (k m : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (t : ℕ → ℝ)
    extends SplitStaticLimit k X y t where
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
  /-- Orientations of the rows orient the link. -/
  link_orientation : (∀ i, ManifoldOrientation 𝓘(ℝ, E) (X i).data.M 4) →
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
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 4) ∞
      (fun z => cone (c.symm z.1, z.2.1, z.2.2)) (c.target ×ˢ (Ioi 0 ×ˢ univ))
  /-- In every link chart the cone map is isometric for `dr² + r² g^N + |dy|²`. -/
  cone_isometry : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) Link,
    ∀ z ∈ c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin k)))),
    ∀ v w : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k),
      metric.inner (cone (c.symm z.1, z.2.1, z.2.2))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 4)
            (fun z => cone (c.symm z.1, z.2.1, z.2.2)) z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 4)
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
          fun p => ENNReal.ofReal (splitConeDensity m k entropy age p.2.1 p.2.2)).restrict
            {p | 0 < p.2.1}) =
      (((riemannianVolumeMeasure (𝓡 4) Limit metric).withDensity
        fun x => ENNReal.ofReal ((4 * Real.pi * age)⁻¹ ^ 2 * Real.exp (-potential x)))).restrict
          (cone '' {p | 0 < p.2.1})

attribute [instance] SplitConeLimit.linkTopology SplitConeLimit.linkCharts
  SplitConeLimit.linkSmooth SplitConeLimit.linkT2 SplitConeLimit.linkCompact

/-- **E3 producer** (`Thm_limit_from_almost_cone`). Split static, selfsimilar
rows and slices of age in `[1, 2]` have a cone limit, given the working
assumption at `Δ`. -/
def SplitConeLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m Δ : ℕ) : Prop :=
  Module.finrank ℝ E = 4 → m + k = 3 → WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ),
  SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    Nonempty (SplitConeLimit k m X y t)

end RicciFlow.Bamler.Structure

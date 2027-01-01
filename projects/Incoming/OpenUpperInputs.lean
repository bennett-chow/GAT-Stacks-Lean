/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import InitialChartMetric
import LabelEstimates
import RicciFlow.Analysis.Metric.LocalSlope

/-! # Scalar trace on the common open and the upper estimate for all pairs -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮II, G; ℝ⟯

/-- Use the affine equation at zero and on the outgoing side. The potentials
converge uniformly on each compact subset. The upper metric bound is local
and uses a single reference metric, with constants allowed to vary by compact. -/
def OpenScalarTrace (g : ℝ → SmoothRiemannianMetric II G)
    (h : SmoothRiemannianMetric II G) (A χ : DifferentialForm II G 2)
    (φ : ℝ → Sc) : Prop :=
  (∀ᶠ t in 𝓝[≥] (0 : ℝ), CanonicalKahler.Hermitian (g t) ∧
    canonicalFundamentalForm (g t) = A + t • χ + manifoldDdc J (φ t) (φ t).contMDiff) ∧
  (∀ K : Set G, IsCompact K → TendstoUniformlyOn (fun t => ⇑(φ t)) (φ 0) (𝓝[>] 0) K) ∧
  ∀ K : Set G, IsCompact K → ∃ L : ℝ, 0 < L ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ K, ∀ v : TangentSpace II y,
      (g t).inner y v v ≤ L * h.inner y v v

/-- Labelled comparison on the common open. Positive-time paths are
allowed to take shortcuts outside it. Only the terminal metric must
give the intrinsic distance on that open. -/
def OpenDistanceUpper (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (G : Type) [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ, E) ∞ G] [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G] : Prop :=
  ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) G) (h : SmoothRiemannianMetric 𝓘(ℝ, E) G)
    (A χ : DifferentialForm 𝓘(ℝ, E) G 2) (φ : ℝ → C^∞⟮𝓘(ℝ, E), G; ℝ⟯),
    OpenScalarTrace g h A χ φ →
    ∀ {Y : Type} [MetricSpace Y] {Z : ℝ → Type} [∀ t, MetricSpace (Z t)]
      (b : G → Y) (a : ∀ t, G → Z t),
    HasShortCurves b →
    (∀ x y, riemannianEDistOf (g 0) x y = edist (b x) (b y)) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y,
      dist (a t x) (a t y) ≤ (riemannianEDistOf (g t) x y).toReal) →
    PairUpper (fun t x y => dist (a t x) (a t y)) (fun x y => dist (b x) (b y))

end MMPCheck.Projective
end

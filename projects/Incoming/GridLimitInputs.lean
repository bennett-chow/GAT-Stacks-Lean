/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import MetricTraceInputs
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Passing the horizontal estimate to the prescribed metric by local contact -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

local notation "JJ" => canonicalRealTangentJ (E := E) (M := G)
local notation "n" => Module.finrank ℝ E

/-- A continuous lower bound on complex Hessians passes to the smooth
limit of the functions. Only uniform convergence on compact sets is used. -/
def ContactLimit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (G : Type*) [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ, E) ∞ G] : Prop :=
  ∀ (L : TangentBundle 𝓘(ℝ, E) G → ℝ), Continuous L →
  ∀ (u : ℕ → G → ℝ) (p : G → ℝ) (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p),
    (∀ K, IsCompact K → TendstoUniformlyOn u p atTop K) →
    (∀ᶠ i in atTop, ∃ hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u i), ∀ x v,
      L ⟨x, v⟩ ≤ manifoldDdc (canonicalRealTangentJ (E := E) (M := G)) (u i) hi x
        ![v, canonicalRealTangentJ (E := E) x v]) →
    ∀ x v, L ⟨x, v⟩ ≤ manifoldDdc (canonicalRealTangentJ (E := E) (M := G)) p hp x
        ![v, canonicalRealTangentJ (E := E) x v]

/-- The step hypotheses concern one fixed positive mesh. -/
def MetricChain [T2Space G] (g : ℕ → SmoothRiemannianMetric I G)
    (h : SmoothRiemannianMetric J B) (f : G → B) (N : ℕ) (τ a : ℝ) : Prop :=
  (∀ x v, a * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ (g 0).inner x v v) ∧
  ∀ k : ℕ, k < N →
    let u := g (k + 1)
    CanonicalKahlerPotential.IsKahler u ∧
    (∀ x, 0 < markedTrace u h f x) ∧ BddAbove (range (markedTrace u h f)) ∧
    (∀ x v w, 2 * τ * ricciTensorBilin u x v w = (g k).inner x v w - u.inner x v w) ∧
    ∃ (ψ : G → ℝ) (K : ℝ), ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ x, ψ x ≤ 0) ∧
      Tendsto ψ (cocompact G) atBot ∧ ∀ x, -K ≤ laplacian (LeviCivita u) u ψ x

/-- At a single fixed final time, the last nodes and the prescribed metric
have the very same background. The potentials need no uniform jet bounds. -/
def GridMetricLimit [T2Space G] [SigmaCompactSpace G] [T2Space B]
    (q : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B) (f : G → B) : Prop :=
  CanonicalKahler.Hermitian q → CanonicalKahlerPotential.IsKahler h →
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  ∀ (a κ t : ℝ), 0 < n → 0 < a → TargetCurvatureBound h κ →
    0 < t → 2 * κ * t < a / n →
  ∀ (A : DifferentialForm I G 2) (p : G → ℝ) (hp : ContMDiff I 𝓘(ℝ) ∞ p),
    canonicalFundamentalForm q = A + manifoldDdc JJ p hp →
  ∀ (u : ℕ → G → ℝ), (∀ K, IsCompact K → TendstoUniformlyOn u p atTop K) →
    (∀ᶠ N in atTop, ∃ (g : ℕ → SmoothRiemannianMetric I G)
      (hu : ContMDiff I 𝓘(ℝ) ∞ (u N)), MetricChain g h f N (t / N) a ∧
        canonicalFundamentalForm (g N) = A + manifoldDdc JJ (u N) hu) →
    ∀ x v, (a / n - 2 * κ * t) * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
      q.inner x v v

end MMPCheck.Projective
end

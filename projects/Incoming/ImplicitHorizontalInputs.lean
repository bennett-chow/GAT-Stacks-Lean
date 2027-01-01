/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import GridLimitInputs
import ImplicitRicciInputs
import PolePullback
import RicciFlow.Analysis.Elliptic.ImplicitGrid

/-! # Horizontal comparison from the actual exponential steps -/

noncomputable section

open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [SigmaCompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

local notation "I" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := G)

variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "J" => 𝓘(ℝ, F)
local notation "n" => Module.finrank ℝ E

/-- The pole is obtained by subtracting the node potential from
the comparison pole. Its real Laplacian then costs at most the dimension. -/
def NodePole (g : SmoothRiemannianMetric I G) : Prop :=
  CanonicalKahlerPotential.IsKahler g →
  ∀ (T r : ℝ), r ∈ Ioo 0 T →
  ∀ (A χ : Form E G 2), ComparisonPoles T A χ →
  ∀ (u : G → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u), BddBelow (range u) →
    canonicalFundamentalForm g = A + r • χ + manifoldDdc JJ u hu →
    ∃ ψ : G → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ x, ψ x ≤ 0) ∧
      Tendsto ψ (cocompact G) atBot ∧ ∀ x, -(n : ℝ) ≤ laplacian (LeviCivita g) g ψ x

/-- Realize a mesh using the fixed mass law of the implicit grid.
The lower comparison at a positive node has no prescribed size. -/
def RealizedGrid (A χ : Form E G 2) (h : SmoothRiemannianMetric J B) (f : G → B)
    (N : ℕ) (s : ℕ → ℝ) (u : ℕ → G → ℝ)
    (m : ℝ → (G → ℝ) → Measure G) (a : ℝ) : Prop :=
  ∃ g : ℕ → SmoothRiemannianMetric I G,
    (∀ x v, a * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ (g 0).inner x v v) ∧
    (∀ k ≤ N, CanonicalKahler.Hermitian (g k) ∧
      ∃ hu : ContMDiff I 𝓘(ℝ) ∞ (u k),
        canonicalFundamentalForm (g k) = A + s k • χ + manifoldDdc JJ (u k) hu) ∧
    ∀ k < N, let j := k + 1
      CanonicalKahlerPotential.IsKahler (g j) ∧ BddBelow (range (u j)) ∧
      m (s j) (u j) = kahlerVolume (g j) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x v,
        c * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ (g j).inner x v v

/-- At the proper observation time the final comparison has the same
coefficient for all refinements of the uniform partition. -/
def ImplicitHorizontal [T2Space B] (Q : SmoothRiemannianMetric I G)
    (h : SmoothRiemannianMetric J B) (f : G → B) : Prop :=
  CanonicalKahler.Hermitian Q → CanonicalKahlerPotential.IsKahler h →
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f → (∀ x, Function.Injective (mfderiv I J f x)) →
  ∀ (q : SmoothRiemannianMetric I G), CanonicalKahlerPotential.IsKahler q →
  ∀ (W : G → ℝ), (∀ x, 0 < W x) →
  ∀ (hW : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.log (W x))) (A χ : Form E G 2),
    (∀ x v w, ((-(1 / 2 : ℝ)) • χ + manifoldDdc JJ _ hW) x ![v, w] =
      ricciFormAt q x v w) →
  ∀ (a κ t T b : ℝ), 0 < n → 0 < a → TargetCurvatureBound h κ →
    t ∈ Ioc 0 T → T < b → 2 * κ * t < a / n → ComparisonPoles b A χ →
  ∀ (p : G → ℝ) (hp : ContMDiff I 𝓘(ℝ) ∞ p),
    canonicalFundamentalForm Q = A + t • χ + manifoldDdc JJ p hp →
  ∀ (P : ℝ → Set (G → ℝ)) (m : ℝ → (G → ℝ) → Measure G) (u₀ : G → ℝ)
    (s : ℕ → ℕ → ℝ) (u : ℕ → ℕ → G → ℝ),
    (∀ N, IsImplicitGrid (adaptedVolume q W) u₀ T P m (N + 1) (s N) (u N)) →
    (∀ N, s N (N + 1) = t) →
    (∀ N, ∀ i < N + 1, s N (i + 1) - s N i = t / ((N : ℝ) + 1)) →
    (∀ N, RealizedGrid A χ h f (N + 1) (s N) (u N) m a) →
    (∀ K, IsCompact K → TendstoUniformlyOn (fun N => u N (N+1)) p atTop K) →
    ∀ x v, (a / n - 2 * κ * t) * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
      Q.inner x v v

end MMPCheck.Projective
end

/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.SchwarzPotentialRealization
import HorizontalInputs
import DifferentialGeometry.Analysis.Heat.MaximumPrinciple

/-! # The discrete Schwarz inequality on the common regular open -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

/-- Real trace. Using the real tangent dimension in the first step
costs a factor two only once. -/
def markedTrace (g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (x : G) : ℝ := 2 * energy g h f x

/-- Contract the old metric and the pullback in the new orthonormal frame. -/
def previousTrace (g₀ g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (x : G) : ℝ :=
  ∑ i, ∑ j, g₀.inner x (frame g x i) (frame g x j) *
    h.inner (f x) (mfderiv I J f x (frame g x i)) (mfderiv I J f x (frame g x j))

/-- First and subsequent inverse trace estimates, and the directional
bound used to pass from the last grid metric to a single test line. -/
def TraceContractions (g₀ g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) : Prop :=
  ∀ x : G, let σ := fun v => h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v)
    let S := markedTrace g h f x
    let Z := previousTrace g₀ g h f x
    (∀ v, σ v ≤ S * g.inner x v v) ∧
    (∀ a : ℝ, 0 < a → (∀ v, a * σ v ≤ g₀.inner x v v) →
      a * S ^ 2 ≤ (Module.finrank ℝ E : ℝ) * Z) ∧
    S ^ 2 ≤ Z * markedTrace g₀ h f x

/-- The original metric step and holomorphic map give the logarithmic
inequality for the unshifted positive trace in real Ricci flow time. -/
def StepSchwarz [T2Space G] [T2Space B] (g₀ g : SmoothRiemannianMetric I G)
    (h : SmoothRiemannianMetric J B) (f : G → B) : Prop :=
  CanonicalKahlerPotential.IsKahler g → CanonicalKahlerPotential.IsKahler h →
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  ∀ κ : ℝ, TargetCurvatureBound h κ →
    (∀ x, 0 < markedTrace g h f x) →
  ∀ τ : ℝ, 0 < τ →
    (∀ x v w, 2 * τ * ricciTensorBilin g x v w = g₀.inner x v w - g.inner x v w) →
    ∀ x, let S := markedTrace g h f x
      (previousTrace g₀ g h f x / S - 1) / τ - 2 * κ * S ≤
        laplacian (LeviCivita g) g (Real.log ∘ markedTrace g h f) x

/-- At fixed step the trace bound and pole cost may depend on the full
mesh. Only the curvature constant is common to all step sizes. -/
def MetricTraceNode [T2Space G] [SigmaCompactSpace G] [T2Space B]
    (g₀ g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) : Prop :=
  CanonicalKahlerPotential.IsKahler g → CanonicalKahlerPotential.IsKahler h →
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  ∀ κ : ℝ, TargetCurvatureBound h κ →
    (∀ x, 0 < markedTrace g h f x) → BddAbove (range (markedTrace g h f)) →
  ∀ τ : ℝ, 0 < τ →
    (∀ x v w, 2 * τ * ricciTensorBilin g x v w = g₀.inner x v w - g.inner x v w) →
  ∀ ψ : G → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ → (∀ x, ψ x ≤ 0) → Tendsto ψ (cocompact G) atBot →
  ∀ K : ℝ, (∀ x, -K ≤ laplacian (LeviCivita g) g ψ x) →
    HorizontalNode (2 * κ) τ (markedTrace g h f) (previousTrace g₀ g h f)

/-- The real trace of the actual grid satisfies the scalar recurrence.
Z is a comparison coefficient. After the first step it may use the sharp
lower bound Sₖ² / Sₖ₋₁ for the old metric contraction. -/
def MetricTraceMesh [T2Space G] [SigmaCompactSpace G] [T2Space B]
    (g : ℕ → SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) : Prop :=
  CanonicalKahlerPotential.IsKahler h → ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  ∀ κ : ℝ, TargetCurvatureBound h κ →
  ∀ (N : ℕ) (τ a : ℝ), 0 < N → 0 < τ → 0 < a →
    (∀ x v, a * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ (g 0).inner x v v) →
    (∀ k : ℕ, k < N →
      let u := g (k + 1)
      CanonicalKahlerPotential.IsKahler u ∧
      (∀ x, 0 < markedTrace u h f x) ∧ BddAbove (range (markedTrace u h f)) ∧
      (∀ x v w, 2 * τ * ricciTensorBilin u x v w = (g k).inner x v w - u.inner x v w) ∧
      ∃ (ψ : G → ℝ) (K : ℝ), ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ x, ψ x ≤ 0) ∧
        Tendsto ψ (cocompact G) atBot ∧ ∀ x, -K ≤ laplacian (LeviCivita u) u ψ x) →
    let S := fun k => markedTrace (g k) h f
    ∃ Z : ℕ → G → ℝ, HorizontalNodes (Module.finrank ℝ E) N a (2 * κ) τ S Z ∧
      ∀ x v, h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ S N x * (g N).inner x v v

end MMPCheck.Projective
end

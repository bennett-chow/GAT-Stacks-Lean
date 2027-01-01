/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import TraceContractions
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # An integrated trace bound on the compact smoothing metrics -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

/-- A scalar Ricci loss accounts for the trace of the curvature error
in the current metric. The separate term with coefficient b allows an
old smoothing with a negative multiple of the marked form. -/
def SmoothingStep (g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (a b c D M : ℝ) (u e : G → ℝ) : Prop :=
  CanonicalKahlerPotential.IsKahler g ∧ ContMDiff I 𝓘(ℝ) ∞ u ∧
  Integrable e (vol g) ∧ (∀ x, 0 ≤ e x) ∧ (∀ x, |u x| ≤ M) ∧
  (∀ x, c * energy g h f x - D ≤ -laplacian (LeviCivita g) g u x) ∧
  ∀ x v, -(a + e x) * g.inner x v v -
    b * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ ricciTensorBilin g x v v

/-- One threshold works for every member of the smoothing sequence.
No positive rank is required at a point of the compact source. -/
def SmoothingTrace (h : SmoothRiemannianMetric J B) (f : G → B) : Prop :=
  CanonicalKahlerPotential.IsKahler h → ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  ∀ (κ a b c D M : ℝ), 0 ≤ κ → TargetCurvatureBound h κ →
    0 ≤ a → 0 ≤ b → 0 < c → 0 ≤ D → 0 ≤ M →
  ∃ R : ℝ, 0 < R ∧ ∀ (g : SmoothRiemannianMetric I G) (u e : G → ℝ),
    SmoothingStep g h f a b c D M u e →
    ∀ U : Set G, MeasurableSet U → (∀ x ∈ U, R ≤ energy g h f x) →
      (vol g).real U ≤ 2 * ∫ x, e x ∂(vol g)

/-- Transfer to a regular open using local uniform convergence of
energies and positive limiting mass on each fixed nonempty open.
The embedding may omit the entire exceptional set. -/
def RegularTraceRecovery (h : SmoothRiemannianMetric J B) (f : G → B) : Prop :=
  CanonicalKahlerPotential.IsKahler h → ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  ∀ (κ a b c D M : ℝ), 0 ≤ κ → TargetCurvatureBound h κ →
    0 ≤ a → 0 ≤ b → 0 < c → 0 ≤ D → 0 ≤ M →
  ∀ (g : ℕ → SmoothRiemannianMetric I G) (u e : ℕ → G → ℝ),
    (∀ j, SmoothingStep (g j) h f a b c D M (u j) (e j)) →
    Tendsto (fun j => ∫ x, e j x ∂(vol (g j))) atTop (𝓝 0) →
  ∀ {X : Type*} [TopologicalSpace X] (l : X → G) (s : X → ℝ),
    IsOpenMap l → Continuous s →
    TendstoLocallyUniformly (fun j => energy (g j) h f ∘ l) s atTop →
    (∀ U : Set X, IsOpen U → U.Nonempty → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ j in atTop, δ ≤ (vol (g j)).real (l '' U)) →
    BddAbove (range s)

end MMPCheck.Projective
end

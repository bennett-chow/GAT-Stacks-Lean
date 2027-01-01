/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SmoothingTrace
import RicciFlow.Analysis.Complex.ComplexMixedTraceVolume

/-! # Metric recovery from pointwise convergence on the regular open -/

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

/-- Smooth compact approximants at one fixed step. Both the loss integral
and the convergence refer to the same metrics. No uniform convergence
or separate assumption on the volume of open sets. -/
def PointwiseRecovery (h : SmoothRiemannianMetric J B) (f : G → B) : Prop :=
  CanonicalKahlerPotential.IsKahler h → ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  ∀ (κ a b c D M : ℝ), 0 ≤ κ → TargetCurvatureBound h κ →
    0 ≤ a → 0 ≤ b → 0 < c → 0 ≤ D → 0 ≤ M →
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (g : ℕ → SmoothRiemannianMetric I G) (u e : ℕ → G → ℝ),
    (∀ j, SmoothingStep (g j) h f a b c D M (u j) (e j)) →
    Tendsto (fun j => ∫ x, e j x ∂(vol (g j))) atTop (𝓝 0) →
  ∀ (Ω : TopologicalSpace.Opens G) (q : SmoothRiemannianMetric I Ω),
    (∀ (x : Ω) (v w : E), Tendsto (fun j => (g j).inner x.val v w) atTop (𝓝 (q.inner x v w))) →
    let F₀ := f ∘ (Subtype.val : Ω → G)
    ∀ x v, δ * h.inner (F₀ x) (mfderiv I J F₀ x v) (mfderiv I J F₀ x v) ≤ q.inner x v v

end MMPCheck.Projective
end

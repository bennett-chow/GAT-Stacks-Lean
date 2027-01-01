/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import MatchedCurvature

/-! # The metric step from the implicit measure equation -/

noncomputable section

open Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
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

/-- Curvature and density are for the same open and reference metric
as in outgoing_weight. Both sides of the measure law use the top power. -/
def ImplicitRicciStep (g₀ g : SmoothRiemannianMetric I G) : Prop :=
  CanonicalKahler.Hermitian g₀ → CanonicalKahlerPotential.IsKahler g →
  ∀ (q : SmoothRiemannianMetric I G), CanonicalKahlerPotential.IsKahler q →
  ∀ (W : G → ℝ), (∀ x, 0 < W x) →
  ∀ (hW : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.log (W x))) (χ : Form E G 2),
    (∀ x v w, ((-(1 / 2 : ℝ)) • χ + manifoldDdc JJ _ hW) x ![v, w] =
      ricciFormAt q x v w) →
  ∀ (τ : ℝ), 0 < τ →
  ∀ (A : Form E G 2) (u₀ u : G → ℝ) (h₀ : ContMDiff I 𝓘(ℝ) ∞ u₀)
      (hu : ContMDiff I 𝓘(ℝ) ∞ u),
    canonicalFundamentalForm g₀ = A + manifoldDdc JJ u₀ h₀ →
    canonicalFundamentalForm g = A + τ • χ + manifoldDdc JJ u hu →
    kahlerVolume g = (adaptedVolume q W).withDensity
      (fun x => ENNReal.ofReal (Real.exp ((u x - u₀ x) / (2 * τ)))) →
    ∀ x v w, 2 * τ * ricciTensorBilin g x v w = g₀.inner x v w - g.inner x v w

end MMPCheck.Projective
end

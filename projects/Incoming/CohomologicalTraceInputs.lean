/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import RicciFlow.Analysis.Complex.NativePhysicalEnergyIntegral
import RicciFlow.Analysis.Complex.AffineBackgroundMass
import RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian

/-! # The signed trace integral at a fixed implicit step -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

/-- Complementary intersection, written with the two-form last to
match continuity of the native wedge-power integral. -/
def traceIntersection {d : ℕ} (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (A χ : Form E G 2) : ℝ :=
  topIntegral b (castForm (by omega) (wedge (formWedgePow A d) χ))

/-- Exact normalization in real Riemannian volume, including complex
dimension one. Both exact perturbations may vary with the smoothing. -/
def CohomologicalTrace {d : ℕ} (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (A χ : Form E G 2) : Prop :=
  Module.finrank ℂ E = d + 1 → IsComplexPairedBasis b →
  exteriorDerivative A = 0 → exteriorDerivative χ = 0 →
  ∀ (g : SmoothRiemannianMetric I G) (R : Form E G 2), CanonicalKahlerPotential.IsKahler g →
    (∀ x v w, R x ![J x v, J x w] = R x ![v, w]) →
    ∀ u ψ : C^∞⟮I, G; ℝ⟯,
    canonicalFundamentalForm g = A + manifoldDdc J u u.contMDiff →
    R = χ + manifoldDdc J ψ ψ.contMDiff →
    Integrable (realTrace g R) (vol g) ∧
    (∫ x, realTrace g R x ∂vol g) =
      2 * ((d.factorial : ℝ)⁻¹ * traceIntersection b A χ)

/-- Only the fixed exceptional intersection is required to be zero.
In particular no signed integrability or asymptotic bound is assumed. -/
def VanishingTrace {d : ℕ} (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (A H χ : Form E G 2) : Prop :=
  Module.finrank ℂ E = d + 1 → IsComplexPairedBasis b →
  exteriorDerivative A = 0 → exteriorDerivative H = 0 → exteriorDerivative χ = 0 →
  traceIntersection b A χ = 0 →
  ∀ (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) →
  ∀ (g : ℕ → SmoothRiemannianMetric I G) (R : ℕ → Form E G 2),
    (∀ j, CanonicalKahlerPotential.IsKahler (g j)) →
    (∀ j x v w, R j x ![J x v, J x w] = R j x ![v, w]) →
    (∀ j, ∃ u ψ : C^∞⟮I, G; ℝ⟯,
      canonicalFundamentalForm (g j) = (A + δ j • H) + manifoldDdc J u u.contMDiff ∧
      R j = χ + manifoldDdc J ψ ψ.contMDiff) →
    (∀ j, Integrable (realTrace (g j) (R j)) (vol (g j))) ∧
    Tendsto (fun j => ∫ x, realTrace (g j) (R j) x ∂vol (g j)) atTop (𝓝 0)

end MMPCheck.Projective
end

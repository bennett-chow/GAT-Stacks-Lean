/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import HeightPower
import HeightComparison
import CohomologicalTraceInputs

/-! # Physical mass of the regularized divisor weights -/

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


/-- Turn the top-form bound into a comparison with one fixed physical
volume. All factors use the same normalization. -/
def PhysicalHeight {d : ℕ} (_hd : Module.finrank ℂ E = d + 1)
    (h g : SmoothRiemannianMetric I G) : Prop :=
  CanonicalKahlerPotential.IsKahler h → CanonicalKahlerPotential.IsKahler g →
  let H := canonicalFundamentalForm h
  ∀ (u ψ : C^∞⟮I, G; ℝ⟯) (B K M : ℝ), 0 ≤ B → 0 ≤ K → 0 ≤ M →
    (∀ x, |u x| ≤ M) → (∀ x, 1 ≤ ψ x) →
    IsSemipositive11 (B • H - (canonicalFundamentalForm g - manifoldDdc J u u.contMDiff)) →
    IsSemipositive11 (K • H - manifoldDdc J ψ ψ.contMDiff) →
    (∫ x, ψ x * realTrace g H x ∂vol g) ≤
      (B + 2 * M * K) ^ d * (2 * ((d : ℝ) + 1) * ∫ x, ψ x ∂vol h)

/-- At each fixed elliptic step the background, height Hessian and
potential bounds are uniform in j only. No weak mixed limit, mixed slot
measures or prior vanishing assertion on the moving measures. -/
def PhysicalWeight (h : SmoothRiemannianMetric I G) (t : C^∞⟮I, G; ℝ⟯) (δ : ℕ → ℝ) : Prop :=
  0 < Module.finrank ℂ E → CanonicalKahlerPotential.IsKahler h →
  (∀ x, 0 ≤ t x) → vol h {x | t x = 0} = 0 →
  (∀ j, δ j ∈ Ioo (0 : ℝ) 1) → Tendsto δ atTop (𝓝 0) →
  let H := canonicalFundamentalForm h
  ∀ (g : ℕ → SmoothRiemannianMetric I G) (u : ℕ → C^∞⟮I, G; ℝ⟯)
    (B K M : ℝ), 0 ≤ B → 0 ≤ K → 0 ≤ M →
    (∀ j, CanonicalKahlerPotential.IsKahler (g j)) →
    (∀ j x, |u j x| ≤ M) →
    (∀ j, IsSemipositive11 (B • H - (canonicalFundamentalForm (g j) -
      manifoldDdc J (u j) (u j).contMDiff))) →
    (∀ j (ψ : C^∞⟮I, G; ℝ⟯), (∀ x, ψ x = 1 + sectionHeight (δ j) (t x)) →
      IsSemipositive11 (K • H - manifoldDdc J ψ ψ.contMDiff)) →
    (∀ j, Integrable (fun x => δ j / (δ j + t x) * realTrace (g j) H x) (vol (g j))) ∧
    Tendsto (fun j => ∫ x, δ j / (δ j + t x) * realTrace (g j) H x ∂vol (g j))
      atTop (𝓝 0)

end MMPCheck.Projective
end

/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import StokesInputSmooth
import RicciFlow.Analysis.Complex.NativeMixedPositivity
import RicciFlow.Analysis.Complex.AffineBackgroundMass

/-! # Bounding a weighted mixed power directly by a fixed background -/

noncomputable section

open Set Filter ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)

/-- Replacing the solution form by the fixed positive form costs one
factor, uniformly over the other closed positive factors. -/
def HeightSlot {n d : ℕ} (h : 2 + 2 * d = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (H S : Form E G 2) : Prop :=
  IsComplexOriented b → IsSemipositive11 H →
  ∀ (u ψ : C^∞⟮I, G; ℝ⟯) (B K M : ℝ), 0 ≤ B → 0 ≤ K → 0 ≤ M →
    (∀ x, |u x| ≤ M) → (∀ x, 1 ≤ ψ x) →
    IsSemipositive11 (B • H - (S - manifoldDdc J u u.contMDiff)) →
    IsSemipositive11 (K • H - manifoldDdc J ψ ψ.contMDiff) →
    ∀ T : Form E G (2 * d), exteriorDerivative T = 0 →
    jPullback jPullbackSmooth T = T → IsStronglyPositive T →
    topIntegral b (ψ • castForm h (wedge S T)) ≤
      (B + 2 * M * K) * topIntegral b (ψ • castForm h (wedge H T))

/-- For S a smooth solution form and H a fixed Kähler form, a height
with upper Hessian control can be tested against H ∧ S^d. The right
side uses only H and a dimension-dependent power of the one-slot cost. -/
def HeightPower {d : ℕ} (b : Module.Basis (Fin ((d + 1) * 2)) ℝ E)
    (H S : Form E G 2) : Prop :=
  IsComplexOriented b → IsClosedReal11 H → IsClosedReal11 S →
  (∀ x v, v ≠ 0 → 0 < H x ![v, J x v]) → (∀ x v, v ≠ 0 → 0 < S x ![v, J x v]) →
  ∀ (u ψ : C^∞⟮I, G; ℝ⟯) (B K M : ℝ), 0 ≤ B → 0 ≤ K → 0 ≤ M →
    (∀ x, |u x| ≤ M) → (∀ x, 1 ≤ ψ x) →
    IsSemipositive11 (B • H - (S - manifoldDdc J u u.contMDiff)) →
    IsSemipositive11 (K • H - manifoldDdc J ψ ψ.contMDiff) →
    topIntegral b (ψ • castForm (by omega) (wedge H (formWedgePow S d))) ≤
      (B + 2 * M * K) ^ d *
        topIntegral b (ψ • castForm (by omega) (wedge H (formWedgePow H d)))

end MMPCheck.Projective
end

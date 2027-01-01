/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import LocalSectionTest
import Anticanonical
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointevaluation

/-! # Reading the two physical volume factors at one common label

The degree m is common, the Cartier indices, frames, constants and
squared weights need not coincide. Use one rational top form on Y.
The determinant Δ is the rational wedge of the coordinate tuple in
that frame. J is the Jacobian of the tuple in the comparison chart,
and ρ is the chart coefficient of the common reference volume.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory DifferentialGeometry.PDE.RicciFlow
namespace MMPCheck.Projective
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]

/-- The actual germ expressions for an inverse canonical section and
the adapted density. The section vanishes wherever its coefficient does. -/
def SectionReading (p : X ⟶ Y) (e : Y.functionField ≃+* X.functionField)
    (P : Sℂ ⟶ X) (s Δ : Y.functionField) (m : ℕ) (J : ℂ) (ρ R u : ℝ) : Prop :=
  let x := P (IsLocalRing.closedPoint ℂ)
  ∃ (ℓ k : ℕ) (d : X.functionField) (a b : X.presheaf.stalk x) (C H : ℝ),
    0 < ℓ ∧ ℓ * k = m ∧ 0 < C ∧ 0 < H ∧ IsUnit b ∧
    algebraMap _ X.functionField b = (e Δ)⁻¹ ^ ℓ / d ∧
    algebraMap _ X.functionField a = e s / d ^ k ∧
    u = C ^ m * ‖nativeDiscPointEvaluation P a‖ ^ 2 / H ^ k ∧
    R * ρ = C * (‖nativeDiscPointEvaluation P b * J ^ ℓ‖ ^ 2 / H) ^ (1 / (ℓ : ℝ)) ∧
    Function.Surjective (p.stalkMap x)

/-- The cross product needed in LocalSectionTest, before taking logs.
No assumption of a nonzero value of the section at the comparison label. -/
def SectionComparison : Prop :=
  ∀ {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]
    (p : X ⟶ Y) (r : Z ⟶ Y)
    (e : Y.functionField ≃+* X.functionField) (f : Y.functionField ≃+* Z.functionField),
    respects_stalks p e → respects_stalks r f →
    ∀ (P : Sℂ ⟶ X) (Q : Sℂ ⟶ Z), P ≫ p = Q ≫ r →
    ∀ (s Δ : Y.functionField) (m : ℕ) (J : ℂ) (ρ R S u v : ℝ),
    Δ ≠ 0 → J ≠ 0 → 0 < ρ →
    SectionReading p e P s Δ m J ρ R u →
    SectionReading r f Q s Δ m J ρ S v →
    u * S ^ m = v * R ^ m

end MMPCheck.Projective
end

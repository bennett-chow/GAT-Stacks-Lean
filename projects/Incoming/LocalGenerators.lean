/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import SectionReading
import AmbientAtlasMorphism
import ProjectiveHausdorff

/-! # Geometric inputs for the anticanonical comparison

The incoming section is required only over one base neighborhood of
its center. There is no outgoing generator assumption. The model frame
and weight must be the ones used in the respective density equations.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

variable {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z]

/-- Cartier data at a center. H is the actual squared norm of 1/d. -/
structure CanonicalPatch {s : X ⟶ Sℂ} [TopologicalSpace (OverPoint s)]
    (x : OverPoint s) (w : X → ℤ) (m : ℕ) where
  ℓ : ℕ
  k : ℕ
  pos : 0 < ℓ
  degree : ℓ * k = m
  d : X.functionField
  equation : LocalEquation (fun y => (ℓ : ℤ) * w y) (x.val pt) d
  C : ℝ
  H : OverPoint s → ℝ
  scale : 0 < C
  weight : 0 < H x
  cont : ContinuousAt H x

/-- The local density formula at a retained smooth label. The nonzero
Jacobian and the reference volume are chosen jointly for the two models. -/
def CanonicalPatch.density {s : X ⟶ Sℂ} [TopologicalSpace (OverPoint s)]
    {x : OverPoint s} {w : X → ℤ} {m : ℕ} (F : CanonicalPatch x w m)
    (p : X ⟶ Y) (e : Y.functionField ≃+* X.functionField) (P : OverPoint s)
    (Δ : Y.functionField) (J : ℂ) (ρ R : ℝ) : Prop :=
  Function.Surjective (p.stalkMap (P.val pt)) ∧
    ∃ b : X.presheaf.stalk (P.val pt), IsUnit b ∧
      algebraMap _ X.functionField b = (e Δ)⁻¹ ^ F.ℓ / F.d ∧
      R * ρ = F.C * (‖nativeDiscPointEvaluation P.val b * J ^ F.ℓ‖ ^ 2 / F.H P) ^
        (1 / (F.ℓ : ℝ))

/-- A local generating section on X, with the Cartier multiples and the
actual chart density calculation. There are no prescribed norm bounds. -/
def LocalGenerators {s : X ⟶ Sℂ} {t : Z ⟶ Sℂ}
    [TopologicalSpace (OverPoint s)] [TopologicalSpace (OverPoint t)]
    (p : X ⟶ Y) (r : Z ⟶ Y) (e : Y.functionField ≃+* X.functionField)
    (f : Y.functionField ≃+* Z.functionField) [Algebra ℂ Y.functionField]
    {n : ℕ} (Q : Module.Basis (Fin n) Y.functionField (KaehlerDifferential ℂ Y.functionField))
    {N : Type*} (a : N → OverPoint s) (b : N → OverPoint t) (R S : N → ℝ) : Prop :=
  ∀ (x : OverPoint s) (z : OverPoint t), x.val ≫ p = z.val ≫ r →
    ∃ (m : ℕ) (U : Y.Opens) (w : Y.functionField)
      (F : CanonicalPatch x (frameOrder e Q) m) (G : CanonicalPatch z (frameOrder f Q) m),
      0 < m ∧ r (z.val pt) ∈ U ∧
      (∀ y : X, p y ∈ U → ∃ d, LocalEquation (fun l => -(m : ℤ) * frameOrder e Q l) y d) ∧
      (∀ y : Z, r y ∈ U → ∃ d, LocalEquation (fun l => -(m : ℤ) * frameOrder f Q l) y d) ∧
      (∀ y : X, p y ∈ U → e w ∈ cartierStalk (fun l => -(m : ℤ) * frameOrder e Q l) y) ∧
      (∃ A : X.presheaf.stalk (x.val pt), IsUnit A ∧
        algebraMap _ X.functionField A = e w / F.d ^ F.k) ∧
      ∀ᶠ pair : OverPoint s × OverPoint t in 𝓝 (x, z), ∀ i, (a i, b i) = pair →
        ∃ (Δ : Y.functionField) (J : ℂ) (ρ : ℝ), Δ ≠ 0 ∧ J ≠ 0 ∧ 0 < ρ ∧
          F.density p e (a i) Δ J ρ (R i) ∧ G.density r f (b i) Δ J ρ (S i)

variable [IsLocallyNoetherian Y]

/-- On ordinary complex points of the given projective models, this is
the log ratio input, with both actual weights read in one reference volume. -/
def ProjectiveSectionBound : Prop :=
  ∀ {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z] [IsLocallyNoetherian Y]
    [Algebra ℂ Y.functionField]
    (p : X ⟶ Y) (r : Z ⟶ Y) (s : X ⟶ Sℂ) (t : Z ⟶ Sℂ) (u : Y ⟶ Sℂ)
    (_ : p ≫ u = s) (_ : r ≫ u = t)
    {i j l : ℕ} (iX : X ⟶ Proj (grading i)) (iZ : Z ⟶ Proj (grading j))
    (iY : Y ⟶ Proj (grading l))
    [IsClosedImmersion iX] [IsClosedImmersion iZ] [IsClosedImmersion iY],
    iX ≫ projectiveBase i = s → iZ ≫ projectiveBase j = t → iY ≫ projectiveBase l = u →
    ∀ (e : Y.functionField ≃+* X.functionField) (f : Y.functionField ≃+* Z.functionField),
    respects_stalks p e → respects_stalks r f → Function.Surjective p →
    (∀ z : Z, Order.coheight z = 1 → Order.coheight (r z) = 1) →
    (∀ y : Y, Order.coheight y = 1 → IsIntegrallyClosed (Y.presheaf.stalk y)) →
    (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) →
    letI := ordinaryTopology s
    letI := ordinaryTopology t
    ∀ {n : ℕ} (Q : Module.Basis (Fin n) Y.functionField (KaehlerDifferential ℂ Y.functionField))
      {N : Type*} (a : N → OverPoint s) (b : N → OverPoint t) (R S : N → ℝ),
      (∀ i, (a i).val ≫ p = (b i).val ≫ r) → (∀ i, 0 < R i) → (∀ i, 0 < S i) →
      LocalGenerators p r e f Q a b R S → ∃ K : ℝ, ∀ i, K ≤ Real.log (R i / S i)

end MMPCheck.Projective
end

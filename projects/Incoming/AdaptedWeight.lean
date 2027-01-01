/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import AdaptedInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # The log-ratio input for the determinant bound on the comparison open

The outgoing measure is already pulled back to V. Use the supplied
adapted weights in a common reference metric. In particular, no
reference measure is transferred across a deleted set.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

open MeasureTheory DifferentialGeometry.Integral.Measure
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The weight on the right ranges over all continuous positive
representatives of the same pulled-back measure. -/
def CommonAdaptedWeight : Prop :=
  ∀ {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z] [IsLocallyNoetherian Y]
    [CompactSpace X] [Algebra ℂ Y.functionField]
    [Algebra ℂ X.functionField] [Algebra ℂ Z.functionField]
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
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) →
    letI := ordinaryTopology s
    letI := ordinaryTopology t
    ∀ (O : Y.Opens) [IsIso (p ∣_ O)] [IsIso (r ∣_ O)]
      {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
      [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      [T2Space V] [SigmaCompactSpace V],
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    ∀ (Q : Module.Basis (Fin (Module.finrank ℂ F)) Y.functionField
      (KaehlerDifferential ℂ Y.functionField))
      (a : V → OverPoint s) (b : V → OverPoint t)
      (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F)
      (h : SmoothRiemannianMetric 𝓘(ℝ, F) V) (R S : V → ℝ)
      (A : AdaptedModel e Q a E h R) (_ : AdaptedModel f Q b E h S),
    Continuous a → (∀ i, (a i).val ≫ p = (b i).val ≫ r) →
    (∀ i, p ((a i).val pt) ∈ O) →
    (∀ x : OverPoint s, GeneratesOver p (frameOrder e Q) A.ℓ (x.val pt)) →
    Continuous S → ∀ μ : Measure V, μ = adaptedVolume h S →
    ∀ q : V → ℝ, Continuous q → (∀ i, 0 < q i) → μ = adaptedVolume h q →
      ∃ K : ℝ, ∀ i, K ≤ Real.log (R i / q i)

end MMPCheck.Projective
end

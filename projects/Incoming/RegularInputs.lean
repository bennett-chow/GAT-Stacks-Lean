/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import PresentedInputs
import RatioRestriction

/-! # Log-ratio comparison directly on the two original regular loci

The two Borel measures and Hermitian volume tests live on separate
manifolds. Only the parametrizations from the third manifold determine
which parts to compare. The common reference metric is arbitrary.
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

open MeasureTheory
attribute [local instance] MvPolynomial.gradedAlgebra
universe v

/-- Derive the log-ratio input of the determinant estimate. Neither
the densities on the common open nor any frame there are given. -/
def RegularWeight : Prop :=
  ∀ {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z] [IsLocallyNoetherian Y]
    [CompactSpace X] [CompactSpace Z]
    (p : X ⟶ Y) (r : Z ⟶ Y) (s : X ⟶ Sℂ) (t : Z ⟶ Sℂ) (u : Y ⟶ Sℂ)
    [IsProper p] [IsProper s] [IsProper t] (_ : p ≫ u = s) (_ : r ≫ u = t)
    {i j l : ℕ} (iX : X ⟶ Proj (grading i)) (iZ : Z ⟶ Proj (grading j))
    (iY : Y ⟶ Proj (grading l))
    [IsClosedImmersion iX] [IsClosedImmersion iZ] [IsClosedImmersion iY],
    iX ≫ projectiveBase i = s → iZ ≫ projectiveBase j = t → iY ≫ projectiveBase l = u →
    (∀ z : Z, Order.coheight z = 1 → Order.coheight (r z) = 1) →
    (∀ y : Y, Order.coheight y = 1 → IsIntegrallyClosed (Y.presheaf.stalk y)) →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) →
    letI := ordinaryTopology s
    letI := ordinaryTopology t
    letI : Algebra ℂ X.functionField := modelScalars s
    letI : Algebra ℂ Z.functionField := modelScalars t
    ∀ (O : Y.Opens) [Nonempty O] [IsIso (p ∣_ O)] [IsIso (r ∣_ O)]
      {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
      {U V N : Type v}
      [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
      [T2Space U] [SigmaCompactSpace U]
      [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      [T2Space V] [SigmaCompactSpace V]
      [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
      [T2Space N] [SigmaCompactSpace N],
    letI : MeasurableSpace U := borel U
    letI : MeasurableSpace V := borel V
    letI : MeasurableSpace N := borel N
    letI : BorelSpace U := ⟨rfl⟩
    letI : BorelSpace V := ⟨rfl⟩
    letI : BorelSpace N := ⟨rfl⟩
    ∀ (a : U → OverPoint s) (b : V → OverPoint t)
      (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F)
      (μ : Measure U) (ν : Measure V) {κ ι : Type*}
      (A : PresentedVolume iX a E μ κ (fun _ => rfl))
      (_ : PresentedVolume iZ b E ν ι (fun _ => rfl)),
    RelativelyAmpleNegative p (fun x => A.D x) →
    ∀ (f : N → U) (g : N → V), nativeDiscPointForward F f → nativeDiscPointForward F g →
    (∀ x, (a (f x)).val ≫ p = (b (g x)).val ≫ r) → (∀ x, p ((a (f x)).val pt) ∈ O) →
    ∀ (_ : SmoothRiemannianMetric 𝓘(ℝ, F) U) (_ : SmoothRiemannianMetric 𝓘(ℝ, F) V)
      (h : SmoothRiemannianMetric 𝓘(ℝ, F) N),
    (∃ R S : N → ℝ, Continuous R ∧ (∀ x, 0 < R x) ∧ μ.comap f = adaptedVolume h R ∧
      Continuous S ∧ (∀ x, 0 < S x) ∧ ν.comap g = adaptedVolume h S) ∧
    ∀ R : N → ℝ, Continuous R → (∀ x, 0 < R x) → μ.comap f = adaptedVolume h R →
    ∀ q : N → ℝ, Continuous q → (∀ x, 0 < q x) → ν.comap g = adaptedVolume h q →
      ∃ K : ℝ, ∀ x, K ≤ Real.log (R x / q x)

end MMPCheck.Projective
end

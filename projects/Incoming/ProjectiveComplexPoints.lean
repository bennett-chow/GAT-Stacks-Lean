/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import SchemePointAnalyticContinuity
import RicciFlow.Topology.ProjectiveSpace.PolynomialLocus
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Proposed geometric interfaces for agreement with Peng. Prop definitions are proof targets. -/

noncomputable section

open CategoryTheory Topology
open scoped Projectivization

namespace AlgebraicGeometry.ProjectiveComplexPoints

open AffineComplexCoordinates

local notation "S" => Spec (CommRingCat.of ℂ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The final topology for all finitely presented affine open charts over ℂ. -/
@[instance_reducible] def ordinaryTopology {X : Scheme.{0}} (sX : X ⟶ S) : TopologicalSpace (OverPoint sX) :=
  sSup {t | ∃ (A : CommRingCat.{0}) (c : ℂ →+* A),
    letI := c.toAlgebra
    ∃ (n r : ℕ) (P : Algebra.Presentation ℂ A (Fin n) (Fin r))
      (j : Spec A ⟶ X) (hj : j ≫ sX = Spec.algebraMap ℂ A),
      IsOpenImmersion j ∧ t = TopologicalSpace.coinduced (coverPointMap sX j hj) (affineTopology P)}

/-- The polynomial grading defining the actual scheme ℙⁿ. -/
abbrev grading (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

/-- The structure map uses precisely the inclusion of constant polynomials in degree zero. -/
def projectiveBase (n : ℕ) : Proj (grading n) ⟶ S :=
  let c : ℂ →+* ↥(grading n 0) :=
    { toFun := fun z => ⟨MvPolynomial.C z, by apply MvPolynomial.isHomogeneous_C⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b) }
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom c)

/-- Absolute projectivity of the given structure morphism, by a closed embedding over ℂ. -/
def HasProjectiveEmbedding {X : Scheme.{0}} (sX : X ⟶ S) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ Proj (grading n)), IsClosedImmersion i ∧ i ≫ projectiveBase n = sX

/-- All original affine open chart maps induce the agreed topology on their images. -/
def AffineChartStatement : Prop :=
  ∀ {X : Scheme.{0}} (sX : X ⟶ S), HasProjectiveEmbedding sX →
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (n r : ℕ)
      (P : Algebra.Presentation ℂ A (Fin n) (Fin r))
      (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
      (hj : j ≫ sX = Spec.algebraMap ℂ A),
      @IsOpenEmbedding _ _ (affineTopology P) (ordinaryTopology sX) (coverPointMap sX j hj)

/-- Every finite affine presentation cover computes the same topology on the same carrier. -/
def CoverTopologyStatement : Prop :=
  ∀ {X : Scheme.{0}} (sX : X ⟶ S), HasProjectiveEmbedding sX →
    ∀ (N : ℕ) (A : Fin N → Type) [∀ k, CommRing (A k)] [∀ k, Algebra ℂ (A k)]
      (j : ∀ k, Spec (CommRingCat.of (A k)) ⟶ X) [∀ k, IsOpenImmersion (j k)]
      (hj : ∀ k, j k ≫ sX = Spec.algebraMap ℂ (A k)) (n r : Fin N → ℕ)
      (P : ∀ k, Algebra.Presentation ℂ (A k) (Fin (n k)) (Fin (r k))),
      (∀ x : X, ∃ k, x ∈ Set.range (j k)) →
        ordinaryTopology sX = familyFinalTopology sX A j hj n r P

/-- Postcomposition of arbitrary projective varieties' over-base points is continuous. -/
def MorphismStatement : Prop :=
  ∀ {X Y : Scheme.{0}} (sX : X ⟶ S) (sY : Y ⟶ S),
    HasProjectiveEmbedding sX → HasProjectiveEmbedding sY →
    ∀ (f : X ⟶ Y) (hf : f ≫ sY = sX),
      @Continuous _ _ (ordinaryTopology sX) (ordinaryTopology sY) (complexPointMap sX sY f hf)

/-- Homogeneous tests identify each image point with its actual homogeneous prime under i.
The displayed homeomorphism uses the quotient topology and the original scheme-point carrier. -/
def ProjectiveLocusStatement : Prop :=
  ∀ {X : Scheme.{0}} (sX : X ⟶ S) (n : ℕ) (i : X ⟶ Proj (grading n))
    [IsClosedImmersion i], i ≫ projectiveBase n = sX →
    ∀ (F : Set (MvPolynomial (Fin (n + 1)) ℂ)),
      (∀ g ∈ F, ∃ d, g.IsHomogeneous d) →
      Set.range i = ProjectiveSpectrum.zeroLocus (grading n) F →
      letI := ordinaryTopology sX
      ∃ e : OverPoint sX ≃ₜ ↥(MvPolynomial.projectiveZeroLocus F),
        ∀ (x : OverPoint sX) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
          Projectivization.mk ℂ v hv = (e x).1 →
          ∀ (g : MvPolynomial (Fin (n + 1)) ℂ) (d : ℕ), g.IsHomogeneous d →
            (g ∈ (i (x.1 (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
              MvPolynomial.eval v g = 0)

end AlgebraicGeometry.ProjectiveComplexPoints

/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import ResolutionLabels
import ProjectiveLabelTransport

/-! # Common labels in a given regular parametrization -/

noncomputable section
open Set Manifold CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck.Projective
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

/-- Use the same map for the projective marking and the lift onto the
entire preimage. Existence of a preimage of each label is enough.
There is no chosen continuous or holomorphic inverse in the premises. -/
def CoveredLabels : Prop :=
  ∀ {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Y) (s : Y ⟶ Sℂ) (sX : X ⟶ Sℂ) (hp : p ≫ s = sX)
    {m n : ℕ} (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion i] [IsClosedImmersion j],
    i ≫ projectiveBase m = sX → j ≫ projectiveBase n = s →
    ∀ (O : Y.Opens) [Nonempty O] [IsIso (p ∣_ O)],
    letI := ordinaryTopology sX
    letI := ordinaryTopology s
    let P := complexPointMap sX s p hp
    let S := {y : OverPoint s | y.val pt ∈ O}
    ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
      {V N : Type} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
      [ChartedSpace F S] [IsManifold 𝓘(ℂ, F) ∞ S],
    nativeDiscPointCompatible n j F (fun y : S => y.val.val) →
    ∀ a : V → OverPoint sX, Topology.IsEmbedding a →
    nativeDiscPointCompatible m i F (fun v => (a v).val) →
    ∀ b : N → V, nativeDiscPointForward F b →
    (∀ y : OverPoint s, y.val pt ∈ O → ∃ x, P (a (b x)) = y) →
    ∃ (D : TopologicalSpace.Opens N) (d : D ≃ₘ⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ S),
      (∀ x, x ∈ D ↔ p ((a (b x)).val pt) ∈ O) ∧
      (∀ x : D, P (a (b x.val)) = (d x).val) ∧
      let k := (Subtype.val : D → N) ∘ d.symm
      nativeDiscPointForward F k ∧ nativeDiscPrincipalRange F (range k) ∧
      (∀ y : S, P (a (b (k y))) = y.val) ∧
      ∀ y : S, ∀ x, P (a (b x)) = y.val → x = k y

end MMPCheck.Projective
end

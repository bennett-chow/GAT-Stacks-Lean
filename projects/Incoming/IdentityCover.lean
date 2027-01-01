/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted transport of an ambient cover across the identity.
-/
import AtlasLines
import AmbientCoverForm

/-! # The same ambient representative at an artificial endpoint

For an identity contraction, the two point types may use different
expressions for the structure map. Their projective embeddings agree
by the linear tests. One target cover therefore models the same form
on every labelled manifold as the original source cover.
-/

open AlgebraicGeometry CategoryTheory Manifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open ComplexManifold.PotentialCurrent
open scoped Manifold ContDiff

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- Transport one cover before choosing the regular locus or its form.
For the identity morphism take the equality of structure maps from
`Category.id_comp` and the equality on points from `Category.comp_id`. -/
theorem identity_cover {M : Scheme.{0}} {n : ℕ} (s s' : M ⟶ Sℂ) (hs : s = s')
    (i : M ⟶ Proj (grading n))
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (f' : OverPoint s' → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep P = 0))
    (hf' : ∀ (y : OverPoint s') (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f' y).rep P = 0))
    (q : OverPoint s → OverPoint s') (hq : ∀ y, (q y).val = y.val) :
    letI := ordinaryTopology s
    letI := ordinaryTopology s'
    ∀ {ι : Type*} (A : KahlerCover (fun y => (f y).rep) ι),
    ∃ A' : KahlerCover (fun y => (f' y).rep) ι,
    ∀ {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
      (lab : V → OverPoint s) (B : Form E V 2),
      ModelsCover A lab B ↔ ModelsCover A' (q ∘ lab) B := by
  subst s'
  have hq' : q = id := funext fun y => Subtype.ext (hq y)
  have he := atlas_lines_unique s i f f' hf hf'
  subst q f'
  intro ι A
  refine ⟨A, ?_⟩
  intro E V _ _ _ _ _ _ lab B
  exact Iff.rfl

end MMPCheck.Projective

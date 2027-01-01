/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted assembly of the affine charts in the Chow–Lu incoming proof.
-/
import AffineCoordinates
import OrdinaryCover
import ProjectiveTests
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Normalized affine embeddings on the original complex points -/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra ratioAlgebra
local notation "S" => Spec (CommRingCat.of ℂ)

private lemma transport_chart {A Y V : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace V]
    {f : A → Y} (hf : IsOpenEmbedding f) {U : Set Y} (hr : Set.range f = U)
    {z : A → V} (hz : IsClosedEmbedding z)
    (test : Y → V → Prop) (ht : ∀ a, test (f a) (z a)) :
    IsOpen U ∧ ∃ w : U → V, IsClosedEmbedding w ∧ ∀ y, test y.val (w y) := by
  subst U
  let e := hf.isEmbedding.toHomeomorph
  refine ⟨hf.isOpen_range, z ∘ e.symm, hz.comp e.symm.isClosedEmbedding, ?_⟩
  intro y
  obtain ⟨a, rfl⟩ := e.surjective y
  rw [Function.comp_apply, e.symm_apply_apply]
  exact ht a

variable {n : ℕ} {M : Scheme.{0}}

/-- The source of an affine chart is defined by the actual image point. -/
def chartDomain (s : M ⟶ S) (j : M ⟶ Proj (grading n)) (b : Fin (n + 1)) :
    Set (OverPoint s) :=
  {y | j (y.val (IsLocalRing.closedPoint ℂ)) ∈ Proj.basicOpen (grading n) (X b)}

/-- The normalized affine chart is open in the given ordinary topology.
Its coordinates embed the entire chart as a closed set in complex affine
space and satisfy the linear relations in the given homogeneous prime. -/
theorem ordinary_ratio_charts (s : M ⟶ S) (j : M ⟶ Proj (grading n))
    [IsClosedImmersion j] (hj : j ≫ projectiveBase n = s) :
    letI := ordinaryTopology s
    ∀ b : Fin (n + 1), IsOpen (chartDomain s j b) ∧
      ∃ w : chartDomain s j b → (Fin (n + 1) → ℂ), IsClosedEmbedding w ∧
        ∀ y, w y b = 1 ∧ ∀ i, X i - C (w y i) * X b ∈
          (j (y.val.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal := by
  classical
  let := ordinaryTopology s
  choose I k ho hr hs hk using projective_quotient_chart s j hj
  let : ∀ b, IsOpenImmersion (k b) := ho
  have hcov := quotient_charts_cover j I k hr
  have hp (b : Fin (n + 1)) :=
    present_coordinates (quotientRatio b (I b)) (quotient_ratio_surjective b (I b))
  choose r P _hval hcoord using hp
  intro b
  let := affineTopology (P b)
  have hmap : IsOpenEmbedding (coverPointMap s (k b) (hk b)) :=
    ordinary_chart s (fun i => RatioRing i ⧸ I i) k hk (fun _ => n + 1) r P hcov b
  have hrange : Set.range (coverPointMap s (k b) (hk b)) = chartDomain s j b := by
    rw [coverPointMap_range s (k b) (hk b), hr b]
    rfl
  let test := fun (y : OverPoint s) (v : Fin (n + 1) → ℂ) =>
    v b = 1 ∧ ∀ i, X i - C (v i) * X b ∈
      (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal
  refine transport_chart hmap hrange (hcoord b) test ?_
  intro a
  constructor
  · change pointAlgEquiv (RatioRing b ⧸ I b) a (Ideal.Quotient.mk (I b) (ratio b b)) = 1
    rw [ratio_self, map_one, map_one]
  · intro i
    exact (chart_linear_test j b (I b) (k b) (hs b) a i _).mpr rfl

end MMPCheck.Projective
end

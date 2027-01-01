/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import IntegralCoordinateMaps
import AffineCoordinates
import Mathlib.RingTheory.NoetherNormalization

/-! # Finite normalization on the actual affine complex point carrier -/

noncomputable section

open AlgebraicGeometry.AffineComplexCoordinates Set

namespace MMPCheck

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r d : ℕ}

/-- The Noether normalization coordinates are the actual point evaluations. -/
def normalizationMap (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A) (a : Point A) (i : Fin d) : ℂ :=
  pointAlgEquiv A a (g (MvPolynomial.X i))

/-- Each integral coordinate satisfies its specialized monic equation on
every complex point. The parameter in the coefficients is precisely the
normalization map, even at a multiple root. -/
theorem specialized_monic (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A)
    (hg : g.toRingHom.IsIntegral) (c : A) :
    ∃ q : Polynomial (MvPolynomial (Fin d) ℂ), q.Monic ∧
      ∀ a : Point A, (q.map (MvPolynomial.eval (normalizationMap g a))).IsRoot
        (pointAlgEquiv A a c) := by
  obtain ⟨q, hm, he⟩ := hg c
  refine ⟨q, hm, ?_⟩
  intro a
  let ε := pointAlgEquiv A a
  have hcomp : ε.toRingHom.comp g.toRingHom =
      MvPolynomial.eval (normalizationMap g a) := by
    change (ε.comp g).toRingHom = _
    rw [comp_pi_eq_aeval]
    rfl
  have h := Polynomial.hom_eval₂ q g.toRingHom ε.toRingHom c
  rw [he, map_zero, hcomp] at h
  rw [Polynomial.IsRoot.def, Polynomial.eval_map]
  exact h.symm

/-- Noether normalization with both ordinary-topological conclusions used
in the approximation proof. The presentation is fixed in the statement. -/
theorem affine_normalization [Nontrivial A] (P : Algebra.Presentation ℂ A (Fin n) (Fin r)) :
    letI := affineTopology P
    ∃ (d : ℕ) (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A),
      Function.Injective g ∧ g.toRingHom.IsIntegral ∧ Continuous (normalizationMap g) ∧
      (∀ y, (normalizationMap g ⁻¹' {y}).Finite) ∧
      ∀ K, IsCompact K → IsCompact (normalizationMap g ⁻¹' K) := by
  let := affineTopology P
  have : Algebra.FinitePresentation ℂ A := P.finitePresentation_of_isFinite
  obtain ⟨k, g, inj, hg⟩ := exists_integral_inj_algHom_of_fg ℂ A
  have ht : Continuous (normalizationMap g) :=
    continuous_pi fun i => evaluation_continuous P (g (MvPolynomial.X i))
  let e := fun (a : Point A) (i : Fin n) => pointAlgEquiv A a (P.val i)
  have he : Topology.IsClosedEmbedding e := Projective.affine_coordinates P
  choose q hm hroot using fun i => specialized_monic g hg (P.val i)
  let p := fun (i : Fin n) (y : Fin k → ℂ) => (q i).map (MvPolynomial.eval y)
  have mp : ∀ i y, (p i y).Monic := fun i y => (hm i).map (MvPolynomial.eval y)
  have hd : ∀ i y, (p i y).natDegree = (q i).natDegree :=
    fun i y => (hm i).natDegree_map (MvPolynomial.eval y)
  have hcont : ∀ i j, Continuous (fun y => (p i y).coeff j) := by
    intro i j
    simp only [p, Polynomial.coeff_map]
    exact MvPolynomial.continuous_eval _
  have root : ∀ a i, (p i (normalizationMap g a)).IsRoot (e a i) := fun a i => hroot i a
  exact ⟨k, g, inj, hg, ht, finite_fibers_of_monic _ e he.injective p mp root,
    compact_preimage_of_monic _ ht e he p mp _ hd hcont root⟩

end MMPCheck
end

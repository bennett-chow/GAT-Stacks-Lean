/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import AffineComplexPointPrincipal
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Constructions

/-!
# Constructed topology on actual affine complex points

The exact accepted SP0 coordinate equivalence supplies the point carrier.
The topology is constructed here; no topology is assumed on `Point A`.
-/

noncomputable section
open CategoryTheory Topology MvPolynomial
namespace AlgebraicGeometry.AffineComplexCoordinates

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}

/-- The ordinary subspace topology on the literal polynomial coordinate zero locus. -/
abbrev coordinateTopology (F : Fin r → MvPolynomial (Fin n) ℂ) :
    TopologicalSpace (ZeroLocus F) :=
  inferInstanceAs (TopologicalSpace {z : Fin n → ℂ // ∀ j, aeval z (F j) = 0})

/-- Construct the topology on the same actual point subtype, using its produced coordinates. -/
abbrev affineTopology (P : Algebra.Presentation ℂ A (Fin n) (Fin r)) :
    TopologicalSpace (Point A) :=
  TopologicalSpace.induced (ofPresentation P) (coordinateTopology P.relation)

/-- The produced coordinate equivalence is a homeomorphism for the constructed topology. -/
def affineHomeomorph (P : Algebra.Presentation ℂ A (Fin n) (Fin r)) :
    letI := affineTopology P
    letI := coordinateTopology P.relation
    Point A ≃ₜ ZeroLocus P.relation := by
  let _ := affineTopology P
  let _ := coordinateTopology P.relation
  exact (ofPresentation P).toHomeomorphOfIsInducing ⟨rfl⟩

/-- The coordinate values remain the same actual algebra generator evaluations. -/
theorem presentation_coordinate (P : Algebra.Presentation ℂ A (Fin n) (Fin r))
    (a : Point A) (i : Fin n) :
    (ofPresentation P a).1 i = pointAlgEquiv A a (P.val i) := by
  change pointAlgEquiv A a (aeval P.val (X i)) = _
  rw [MvPolynomial.aeval_X]

/-- Every actual source element evaluates continuously, by its polynomial representative. -/
theorem evaluation_continuous (P : Algebra.Presentation ℂ A (Fin n) (Fin r)) (q : A) :
    letI := affineTopology P
    Continuous (fun a : Point A => pointAlgEquiv A a q) := by
  let _ := affineTopology P
  let _ := coordinateTopology P.relation
  obtain ⟨p, rfl⟩ := P.aeval_val_surjective q
  have hc : Continuous (fun a : Point A => (ofPresentation P a).1) :=
    continuous_subtype_val.comp (affineHomeomorph P).continuous
  have hp := (MvPolynomial.continuous_eval p).comp hc
  change Continuous (fun a : Point A => pointAlgEquiv A a (aeval P.val p))
  convert hp using 1
  funext a
  exact AlgHom.congr_fun (comp_pi_eq_aeval (aeval P.val) (pointAlgEquiv A a)) p

/-- Genuine scheme principal domains are open in the newly constructed analytic topology. -/
theorem principalDomain_isOpen (P : Algebra.Presentation ℂ A (Fin n) (Fin r)) (f : A) :
    letI := affineTopology P
    IsOpen (principalDomain f) := by
  let _ := affineTopology P
  have h : principalDomain f =
      (fun a : Point A => pointAlgEquiv A a f) ⁻¹' {z : ℂ | z ≠ 0} := by
    ext a
    exact mem_principalDomain_iff f a
  rw [h]
  exact isOpen_ne.preimage (evaluation_continuous P f)

/-- The actual inclusion of a principal domain is an open embedding, not an assumed chart field. -/
theorem principalDomain_openEmbedding
    (P : Algebra.Presentation ℂ A (Fin n) (Fin r)) (f : A) :
    letI := affineTopology P
    IsOpenEmbedding (Subtype.val : principalDomain f → Point A) := by
  let _ := affineTopology P
  exact (principalDomain_isOpen P f).isOpenEmbedding_subtypeVal

/-- Every fixed actual fraction formula is continuous on its exact nonvanishing domain. -/
theorem fraction_continuous (P : Algebra.Presentation ℂ A (Fin n) (Fin r))
    (f b : A) (k : ℕ) :
    letI := affineTopology P
    Continuous (fun a : principalDomain f =>
      pointAlgEquiv A a.1 b / (pointAlgEquiv A a.1 f) ^ k) := by
  let _ := affineTopology P
  exact ((evaluation_continuous P b).comp continuous_subtype_val).div
    (((evaluation_continuous P f).comp continuous_subtype_val).pow k)
    (fun a => pow_ne_zero k ((mem_principalDomain_iff f a.1).mp a.2))

/-- Convert actual raw finite-presentation data to the existing pinned presentation structure. -/
def presentationOfSurjection (π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (F : Fin r → MvPolynomial (Fin n) ℂ) (hπ : Function.Surjective π)
    (hker : Ideal.span (Set.range F) = RingHom.ker π) :
    Algebra.Presentation ℂ A (Fin n) (Fin r) := by
  have he : aeval (R := ℂ) (fun i => π (X i)) = π := by
    simpa only [Function.comp_def] using (MvPolynomial.aeval_unique π).symm
  let G := Algebra.Generators.ofSurjective (R := ℂ) (S := A) (fun i => π (X i))
    (by
      change Function.Surjective (aeval (R := ℂ) (fun i => π (X i)))
      rw [he]
      exact hπ)
  refine { G with relation := F, span_range_relation_eq_ker := ?_ }
  rw [G.ker_eq_ker_aeval_val]
  change Ideal.span (Set.range F) = RingHom.ker (aeval (fun i => π (X i)))
  rw [he]
  exact hker

end AlgebraicGeometry.AffineComplexCoordinates
end

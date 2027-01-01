/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import AffineDomainTransfer
import ProjectiveConnectedFibers
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! # Ordinary preconnectedness from Zariski preconnectedness

Compare the actual point map with the underlying scheme morphism. Only
two mathematical hypotheses remain. The first is on affine domains,
the second is on Zariski fibers at closed points.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open AlgebraicGeometry.AffineComplexCoordinates AlgebraicGeometry.ProjectiveComplexPoints
open AlgebraicGeometry.ProjectiveConnectedFibers

namespace MMPCheck

local notation "S" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}} (s : M ⟶ S) (r : X ⟶ S)

/-- The ordinary points lying over any Zariski-closed preconnected
subset are preconnected. The scheme M may be reducible or nonreduced. -/
theorem ordinary_preconnected_closed [LocallyOfFiniteType s]
    (h : AffineDomainPreconnected)
    (K : Set M) (hk : IsClosed K) (hc : _root_.IsPreconnected K) :
    letI := ordinaryTopology s
    _root_.IsPreconnected (underlyingPoint s ⁻¹' K) := by
  let := ordinaryTopology s
  have : JacobsonSpace M := LocallyOfFiniteType.jacobsonSpace s
  have onto : closedPoints M ⊆ range (underlyingPoint s) := by
    intro x hx
    obtain ⟨y, hy⟩ := (pointEquivClosedPoint s).surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  refine preconnected_preimage_of_affine_domains (underlyingPoint s) onto K hk hc ?_
  intro x _
  let i := M.affineOpenCover.idx x
  let A := M.affineOpenCover.X i
  let j := M.affineOpenCover.f i
  let := (coverScalarMap s M.affineOpenCover i).toAlgebra
  have hj : j ≫ s = Spec.algebraMap ℂ A := (coverScalarMap_spec s M.affineOpenCover i).symm
  have hf : LocallyOfFiniteType (Spec.algebraMap ℂ A) := by
    rw [← hj]
    exact inferInstanceAs (LocallyOfFiniteType (M.affineOpenCover.f i ≫ s))
  have : Algebra.FiniteType ℂ A := by
    rw [← RingHom.finiteType_algebraMap]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hf
  have : Algebra.FinitePresentation ℂ A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n, k, ⟨P⟩⟩ := Algebra.Presentation.exists_presentation_fin ℂ A
  exact ⟨A, inferInstance, Algebra.FiniteType.isNoetherianRing ℂ A, j,
    j.isOpenEmbedding, M.affineOpenCover.covers x, prime_piece_preconnected s P j hj h⟩

/-- The set on the right is a preimage under the original morphism of schemes.
There is no analytification of the scheme fiber in this identity. -/
theorem literal_fiber_eq [LocallyOfFiniteType r] (p : M ⟶ X) (hp : p ≫ r = s)
    (x : OverPoint r) :
    complexPointMap s r p hp ⁻¹' {x} =
      underlyingPoint s ⁻¹' (p ⁻¹' {underlyingPoint r x}) := by
  ext y
  change complexPointMap s r p hp y = x ↔ p (underlyingPoint s y) = underlyingPoint r x
  constructor
  · intro e
    exact congrArg (underlyingPoint r) e
  · intro e
    exact (pointEquivClosedPoint r).injective (Subtype.ext e)

/-- Restricted statement at the precise complex point in the ordinary topology. -/
theorem ordinary_fiber_preconnected [LocallyOfFiniteType s] [LocallyOfFiniteType r]
    (h : AffineDomainPreconnected) (p : M ⟶ X) (hp : p ≫ r = s)
    (x : OverPoint r) (hc : _root_.IsPreconnected (p ⁻¹' {underlyingPoint r x})) :
    letI := ordinaryTopology s
    _root_.IsPreconnected (complexPointMap s r p hp ⁻¹' {x}) := by
  let := ordinaryTopology s
  rw [literal_fiber_eq s r p hp x]
  have hx : IsClosed ({underlyingPoint r x} : Set X) := (pointEquivClosedPoint r x).property
  exact ordinary_preconnected_closed s h _ (hx.preimage p.continuous) hc

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Finite type of the exact projective base map. This is the finite-type
part of Peng Lu's native_disc_marking_pointgrading argument in #2176. -/
theorem embedding_finite_type (hs : HasProjectiveEmbedding s) : LocallyOfFiniteType s := by
  classical
  obtain ⟨n, j, hi, h⟩ := hs
  let c : ℂ →+* ↥(grading n 0) :=
    { toFun := fun z => ⟨MvPolynomial.C z, by apply MvPolynomial.isHomogeneous_C⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)
      map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b) }
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  have hgen : Algebra.adjoin (grading n 0) (range v) = ⊤ := by
    let T := Algebra.adjoin (grading n 0) (range v)
    refine top_unique fun p hmem => ?_
    clear hmem
    induction p using MvPolynomial.induction_on with
    | C z => exact T.algebraMap_mem (c z)
    | add p q hp hq => exact T.add_mem hp hq
    | mul_X p i hp => exact T.mul_mem hp (Algebra.subset_adjoin (mem_range_self i))
  have hbij : Function.Bijective c := by
    constructor
    · intro a b hab
      exact MvPolynomial.C_injective (Fin (n + 1)) ℂ (congrArg Subtype.val hab)
    · intro z
      have hz : z.val.totalDegree = 0 :=
        (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (n + 1))).mpr z.property
      exact ⟨z.val.coeff 0, Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz).symm⟩
  let e := Spec.map (CommRingCat.ofHom c)
  have : IsIso e := isIso_SpecMap_iff.mpr hbij
  have : Algebra.FiniteType (grading n 0) (MvPolynomial (Fin (n + 1)) ℂ) := by
    refine ⟨(Set.finite_range v).toFinset, ?_⟩
    rwa [Set.Finite.coe_toFinset]
  rw [← h]
  exact inferInstanceAs (LocallyOfFiniteType (j ≫ Proj.toSpecZero (grading n) ≫ e))

/-- The remaining scheme input involves only closed points. -/
def ZariskiFiberPreconnected : Prop :=
  ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X] (s : M ⟶ S) (r : X ⟶ S)
    (p : M ⟶ X), p ≫ r = s → HasProjectiveEmbedding s → HasProjectiveEmbedding r →
    ProjectiveOver r p → BirationalOnDenseOpens p → NormalLocalRings X →
    ∀ x : X, IsClosed ({x} : Set X) → _root_.IsPreconnected (p ⁻¹' {x})

/-- Use the exact #2175 definitions of the algebraic conditions and the ordinary
topology, with the restricted conclusion required by #2176. -/
theorem exceptional_fiber_of_domain_and_zariski
    (hd : AffineDomainPreconnected) (hz : ZariskiFiberPreconnected)
    [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (hp : p ≫ r = s)
    (hs : HasProjectiveEmbedding s) (hr : HasProjectiveEmbedding r)
    (hpj : ProjectiveOver r p) (hb : BirationalOnDenseOpens p) (hn : NormalLocalRings X) :
    letI := ordinaryTopology s
    ∀ x : OverPoint r, (complexPointMap s r p hp ⁻¹' {x}).Nontrivial →
      _root_.IsPreconnected (complexPointMap s r p hp ⁻¹' {x}) := by
  have := embedding_finite_type s hs
  have := embedding_finite_type r hr
  let := ordinaryTopology s
  intro x _
  exact ordinary_fiber_preconnected s r hd p hp x
    (hz s r p hp hs hr hpj hb hn _ (pointEquivClosedPoint r x).property)

end MMPCheck
end

import Continuation.GeometricEvenModels.Family
import Smoothability.LinearAlgebra.IntegralLattice.StandardEven
import Smoothability.LinearAlgebra.IntegralLattice.IndefiniteClassification
import Smoothability.LinearAlgebra.BilinearForm.StandardComparison
import Smoothability.Topology.IntersectionClassification

/-! The original integral form of the oriented geometric even model in signed block coordinates. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson TauCeti.IntegralLattice
namespace Smoothability.Realization.OrientedFourModel

private theorem empty_model_form (A : OrientedFourModel) (ε : ℤ)
    (hr : Module.finrank ℤ (IntegralH2 A.carrier) = 0) :
    Nonempty ((intersectionForm A.fundamental).IsometryEquiv
      (e8HyperbolicLattice ε 0 0).integralForm) := by
  let := integralH2_free A.fundamental A.isFundamental
  let := integralH2_finite A.fundamental A.isFundamental
  let : Subsingleton (IntegralH2 A.carrier) := (Module.finrank_zero_iff (R := ℤ)).mp hr
  let : Subsingleton (e8HyperbolicLattice ε 0 0) :=
    (Module.finrank_zero_iff (R := ℤ)).mp (finrank_e8HyperbolicLattice ε 0 0)
  refine ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton _ _, map_app' := ?_ }⟩
  intro x y
  rw [show x = 0 from Subsingleton.elim _ _]
  simp

private theorem even_model_form_of_invariants (A : OrientedFourModel) (ε : ℤ) (hε : IsUnit ε)
    (n r : ℕ) (hr : Module.finrank ℤ (IntegralH2 A.carrier) = 22 * n + 2 * r)
    (hs : intersectionSignature A.fundamental A.isFundamental = ε * (16 * n))
    (he : ∀ a, Even (intersectionForm A.fundamental a a)) :
    Nonempty ((intersectionForm A.fundamental).IsometryEquiv
      (e8HyperbolicLattice ε (2 * n) (3 * n + r)).integralForm) := by
  by_cases hm : 0 < 3 * n + r
  · let L := intersectionLattice A.fundamental A.isFundamental
    have hI : L.IsIndefinite := by
      rw [isIndefinite_iff_sigPos_pos_and_sigNeg_pos]
      have hdim : 22 * n + 2 * r = L.sigPos + L.sigNeg :=
        hr.symm.trans (integralH2_finrank_eq_inertia_sum A.fundamental A.isFundamental)
      change (L.sigPos : ℤ) - L.sigNeg = ε * (16 * n) at hs
      rcases Int.isUnit_iff.mp hε with h | h
      · simp only [h, one_mul] at hs
        omega
      · simp only [h, neg_one_mul] at hs
        omega
    have hr' : Module.finrank ℤ L = 8 * (2 * n) + 2 * (3 * n + r) := by
      rw [show Module.finrank ℤ L = _ from
        intersectionLattice_finrank A.fundamental A.isFundamental,
        hr]
      omega
    have hs' : L.signatureNumber = ε * (8 * ((2 * n : ℕ) : ℤ)) := by
      change intersectionSignature A.fundamental A.isFundamental = _
      rw [hs, Nat.cast_mul, Nat.cast_ofNat]
      ring
    obtain ⟨e⟩ := L.nonempty_isometry_e8Hyperbolic_of_rank_signatureNumber
      (isUnimodular_intersectionLattice _ _) hI ((intersectionLattice_isEven_iff _ _).mpr he)
      hε (2 * n) (3 * n + r) hm hr' hs'
    exact ⟨(intersectionLatticeIsometry A.fundamental A.isFundamental).trans
      e.integralFormIsometryEquiv⟩
  · have hn : n = 0 := by omega
    have hzero : r = 0 := by omega
    subst n r
    exact empty_model_form A ε (by simpa using hr)

/-- The integral isometry involves the actual cup pairing on the specified oriented geometric
model, including either sign and all zero and nonzero multiplicities. -/
theorem evenModel_intersectionForm_isometry (ε : ℤ) (hε : IsUnit ε) (n r : ℕ) :
    Nonempty ((intersectionForm (evenModel ε n r).fundamental).IsometryEquiv
      (e8HyperbolicLattice ε (2 * n) (3 * n + r)).integralForm) := by
  obtain ⟨hr, hs, he⟩ := evenModel_invariants ε hε n r
  exact even_model_form_of_invariants (evenModel ε n r) ε hε n r hr hs he

end Smoothability.Realization.OrientedFourModel

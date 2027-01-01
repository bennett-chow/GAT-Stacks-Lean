import Continuation.AdmissibleIntersectionForms.Even
import Continuation.AdmissibleIntersectionForms.Odd
import Smoothability.LinearAlgebra.BilinearForm.PredicateTransport

/-! Definiteness and numerical restrictions recovered from the integral block presentations. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open TauCeti.IntegralLattice
namespace Smoothability
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

omit [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M] in
theorem signedDiagonal_conditions (u : integralSingularHomology 4 M) {p q : ℕ}
    (hp : 0 < p + q) (e : (intersectionForm u).IsometryEquiv (integralSignedDiagonal p q)) :
    (IsDefinite (intersectionForm u) → IsSignedStandard (intersectionForm u)) ∧
      ¬∀ a : IntegralH2 M, Even (intersectionForm u a a) := by
  constructor
  · intro hd
    apply (isSignedStandard_iff_of_isometry e).mpr
    apply (isSignedStandard_iff_hasUnitDiagonalization_of_isDefinite _
      ((isDefinite_iff_of_isometry e).mp hd)).mpr
    exact ⟨p + q, _, isUnit_signedDiagonalWeights p q, ⟨.refl _⟩⟩
  · intro h
    let i : Fin (p + q) := ⟨0, hp⟩
    let v := Pi.basisFun ℤ (Fin (p + q)) i
    have he := h (e.symm v)
    rw [e.symm.map_app] at he
    simp only [v, integralSignedDiagonal, integralDiagonal_basis_apply, ite_true] at he
    obtain ⟨k, hk⟩ := he
    rcases Int.isUnit_iff.mp (isUnit_signedDiagonalWeights p q i) with h | h <;> omega

private theorem signedStandard_of_rank_zero
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hr : Module.finrank ℤ (IntegralH2 M) = 0) : IsSignedStandard (intersectionForm u) := by
  let := integralH2_finite u hu
  let := integralH2_free u hu
  let : Subsingleton (IntegralH2 M) := (Module.finrank_zero_iff (R := ℤ)).mp hr
  let e : IntegralH2 M ≃ₗ[ℤ] (Fin 0 → ℤ) := LinearEquiv.ofSubsingleton _ _
  refine Or.inl ⟨0, e, ?_⟩
  intro a b
  rw [show a = 0 from Subsingleton.elim _ _]
  simp

theorem evenBlock_conditions (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    {ε : ℤ} (hε : IsUnit ε) (n r : ℕ) (e : (intersectionForm u).IsometryEquiv
      (e8HyperbolicLattice ε (2 * n) (3 * n + r)).integralForm) :
    (IsDefinite (intersectionForm u) → IsSignedStandard (intersectionForm u)) ∧
      (16 : ℤ) ∣ intersectionSignature u hu ∧
      11 * |intersectionSignature u hu| ≤ 8 * (Module.finrank ℤ (IntegralH2 M) : ℤ) := by
  let L := e8HyperbolicLattice ε (2 * n) (3 * n + r)
  let f := (intersectionLatticeIsometry u hu).symm.trans e
  let T : Isometry (intersectionLattice u hu) L := Isometry.ofCarrierEquiv f.toLinearEquiv
    (fun a b => f.map_app b a)
  have hs : intersectionSignature u hu = ε * (8 * ((2 * n : ℕ) : ℤ)) :=
    T.signatureNumber_eq.trans (signatureNumber_e8HyperbolicLattice hε _ _)
  have hr := e.toLinearEquiv.finrank_eq.trans (finrank_e8HyperbolicLattice ε (2 * n) (3 * n + r))
  refine ⟨?_, ?_⟩
  · intro hd
    by_cases hm : 0 < 3 * n + r
    · let : L.IsNondegenerate := ⟨(isUnimodular_e8HyperbolicLattice hε _ _).nondegenerate⟩
      exact False.elim (((L.not_integral_isDefinite_iff_isIndefinite).mpr
        (isIndefinite_e8HyperbolicLattice _ _ _ hm)) ((isDefinite_iff_of_isometry e).mp hd))
    · exact signedStandard_of_rank_zero u hu (by omega)
  · rw [hs, hr]
    push_cast
    have hp : 0 ≤ 8 * (2 * (n : ℤ)) := by positivity
    rcases Int.isUnit_iff.mp hε with rfl | rfl
    · rw [one_mul, abs_of_nonneg hp]
      omega
    · rw [neg_one_mul, abs_neg, abs_of_nonneg hp]
      omega

end Smoothability

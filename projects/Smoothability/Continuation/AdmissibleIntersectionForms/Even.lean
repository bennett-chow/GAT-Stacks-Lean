import Continuation.AdmissibleIntersectionForms.Standard
import Continuation.SmoothRokhlin.Atlas
import Smoothability.LinearAlgebra.IntegralLattice.StandardEven
import Smoothability.LinearAlgebra.IntegralLattice.IndefiniteClassification
import Smoothability.LinearAlgebra.BilinearForm.StandardComparison
import Smoothability.Topology.IntersectionClassification

/-! The signed E₈ and hyperbolic blocks of an admissible original even intersection form. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open TauCeti.IntegralLattice
open scoped Manifold ContDiff
namespace Smoothability
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

omit [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M] in
private theorem zero_rank_of_even_signedStandard
    (u : integralSingularHomology 4 M)
    (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (hstd : IsSignedStandard (intersectionForm u)) : Module.finrank ℤ (IntegralH2 M) = 0 := by
  obtain ⟨n, ε, hε, ⟨e⟩⟩ := exists_constant_diagonal_of_signedStandard (intersectionForm u) hstd
  have hr : n = Module.finrank ℤ (IntegralH2 M) := by simpa using e.toLinearEquiv.finrank_eq
  by_contra! h
  let i : Fin n := ⟨0, by omega⟩
  let v := Pi.basisFun ℤ (Fin n) i
  have hv := he (e v)
  rw [e.map_app] at hv
  simp only [v, integralDiagonal_basis_apply, ite_true] at hv
  obtain ⟨k, hk⟩ := hv
  rcases Int.isUnit_iff.mp hε with rfl | rfl <;> omega

/-- The zero-rank original form is isometric to the empty E₈ and hyperbolic sum. -/
theorem intersectionForm_empty_even_of_rank_zero
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hr : Module.finrank ℤ (IntegralH2 M) = 0) :
    Nonempty ((intersectionForm u).IsometryEquiv (e8HyperbolicLattice 1 0 0).integralForm) := by
  let := integralH2_free u hu
  let := integralH2_finite u hu
  let : Subsingleton (IntegralH2 M) := (Module.finrank_zero_iff (R := ℤ)).mp hr
  let : Subsingleton (e8HyperbolicLattice 1 0 0) :=
    (Module.finrank_zero_iff (R := ℤ)).mp (finrank_e8HyperbolicLattice 1 0 0)
  refine ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton _ _, map_app' := ?_ }⟩
  intro x y
  rw [show x = 0 from Subsingleton.elim _ _]
  simp

/-- Numerical admissibility gives an actual integral isometry to 2n signed E₈ blocks
and 3n+r hyperbolic planes, including the empty presentation. -/
theorem intersectionForm_even_eight_hyperbolic_presentation
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (hd : IsDefinite (intersectionForm u) → IsSignedStandard (intersectionForm u))
    (h16 : (16 : ℤ) ∣ intersectionSignature u hu)
    (hb : 11 * |intersectionSignature u hu| ≤ 8 * (Module.finrank ℤ (IntegralH2 M) : ℤ)) :
    ∃ ε : ℤ, IsUnit ε ∧ ∃ n r : ℕ, Nonempty ((intersectionForm u).IsometryEquiv
      (e8HyperbolicLattice ε (2 * n) (3 * n + r)).integralForm) := by
  by_cases hD : IsDefinite (intersectionForm u)
  · exact ⟨1, isUnit_one, 0, 0, intersectionForm_empty_even_of_rank_zero u hu
      (zero_rank_of_even_signedStandard u he (hd hD))⟩
  obtain ⟨n, r, hn, hr⟩ := (intersection_eleven_eighths_iff_exists_counts u hu h16).mp hb
  have hl := (intersectionLattice_isIndefinite_iff u hu).mpr hD
  have hin := (isIndefinite_iff_sigPos_pos_and_sigNeg_pos _).mp hl
  have hdim := integralH2_finrank_eq_inertia_sum u hu
  have hm : 0 < 3 * n + r := by omega
  have ha : |intersectionSignature u hu| = 16 * (n : ℤ) := by
    rw [← Int.natCast_natAbs, hn]
    rfl
  have hs : ∃ ε : ℤ, IsUnit ε ∧ intersectionSignature u hu = ε * (8 * ((2 * n : ℕ) : ℤ)) := by
    by_cases hp : 0 ≤ intersectionSignature u hu
    · refine ⟨1, isUnit_one, ?_⟩
      rw [abs_of_nonneg hp] at ha
      push_cast
      linarith
    · refine ⟨-1, isUnit_neg_one, ?_⟩
      rw [abs_of_neg (lt_of_not_ge hp)] at ha
      push_cast
      linarith
  obtain ⟨ε, hε, hs⟩ := hs
  obtain ⟨e⟩ := (intersectionLattice u hu).nonempty_isometry_e8Hyperbolic_of_rank_signatureNumber
    (isUnimodular_intersectionLattice u hu) hl ((intersectionLattice_isEven_iff u hu).mpr he)
    hε (2 * n) (3 * n + r) hm (by rw [intersectionLattice_finrank, hr]; omega) hs
  exact ⟨ε, hε, n, r, ⟨(intersectionLatticeIsometry u hu).trans e.integralFormIsometryEquiv⟩⟩

end Smoothability

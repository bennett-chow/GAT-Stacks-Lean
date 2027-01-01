import Continuation.GeometricModelSums.Model
import Smoothability.Topology.IntersectionOrthogonalSum

/-! Rank, signed signature and integral evenness for sums of named oriented geometric models. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
namespace Smoothability.Realization.OrientedFourModel

theorem sum_finrank (A B : OrientedFourModel) :
    Module.finrank ℤ (IntegralH2 (sum A B).carrier) =
      Module.finrank ℤ (IntegralH2 A.carrier) + Module.finrank ℤ (IntegralH2 B.carrier) := by
  obtain ⟨e⟩ := sum_intersection_isometry A B
  exact integralH2_finrank_orthogonalSum (sum A B).fundamental A.fundamental A.isFundamental
    B.fundamental B.isFundamental e

theorem sum_signature (A B : OrientedFourModel) :
    intersectionSignature (sum A B).fundamental (sum A B).isFundamental =
      intersectionSignature A.fundamental A.isFundamental +
        intersectionSignature B.fundamental B.isFundamental := by
  obtain ⟨e⟩ := sum_intersection_isometry A B
  exact intersectionSignature_orthogonalSum (sum A B).fundamental (sum A B).isFundamental
    A.fundamental A.isFundamental B.fundamental B.isFundamental e

theorem sum_even_iff (A B : OrientedFourModel) :
    (∀ a, Even (intersectionForm (sum A B).fundamental a a)) ↔
      (∀ a, Even (intersectionForm A.fundamental a a)) ∧
        ∀ b, Even (intersectionForm B.fundamental b b) := by
  obtain ⟨e⟩ := sum_intersection_isometry A B
  exact intersection_even_orthogonalSum_iff (sum A B).fundamental A.fundamental B.fundamental e

/-- Append n copies of B to a specified first geometric summand A. -/
def appendCopies (A B : OrientedFourModel) : ℕ → OrientedFourModel
  | 0 => A
  | n + 1 => sum (appendCopies A B n) B

theorem appendCopies_finrank (A B : OrientedFourModel) (n : ℕ) :
    Module.finrank ℤ (IntegralH2 (appendCopies A B n).carrier) =
      Module.finrank ℤ (IntegralH2 A.carrier) + n * Module.finrank ℤ (IntegralH2 B.carrier) := by
  induction n with
  | zero =>
    exact ((congrArg (Module.finrank ℤ (IntegralH2 A.carrier) + ·) (Nat.zero_mul _)).trans
      (Nat.add_zero _)).symm
  | succ n ih =>
    rw [appendCopies, sum_finrank, ih, Nat.succ_mul, Nat.add_assoc]

theorem appendCopies_signature (A B : OrientedFourModel) (n : ℕ) :
    intersectionSignature (appendCopies A B n).fundamental (appendCopies A B n).isFundamental =
      intersectionSignature A.fundamental A.isFundamental +
        n * intersectionSignature B.fundamental B.isFundamental := by
  induction n with
  | zero => simp [appendCopies]
  | succ n ih =>
    rw [appendCopies, sum_signature, ih, Nat.cast_succ]
    ring

theorem appendCopies_even (A B : OrientedFourModel) (n : ℕ)
    (hA : ∀ a, Even (intersectionForm A.fundamental a a))
    (hB : ∀ b, Even (intersectionForm B.fundamental b b)) :
    ∀ a, Even (intersectionForm (appendCopies A B n).fundamental a a) := by
  induction n with
  | zero => exact hA
  | succ n ih => exact (sum_even_iff _ _).mpr ⟨ih, hB⟩

end Smoothability.Realization.OrientedFourModel

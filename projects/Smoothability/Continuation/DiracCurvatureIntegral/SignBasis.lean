module

public import TauCeti.LinearAlgebra.Orientation.Basis

/-! Relative orientation signs commute with the actual linear transport. -/
public section
noncomputable section
namespace Orientation
variable {R E F ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [Fintype ι] [DecidableEq ι]

/-- Transporting an orientation and a basis by the same linear equivalence preserves
 their relative sign, including the empty basis. -/
theorem signBasis_map (o : Orientation R E ι) (b : Module.Basis ι R E) (A : E ≃ₗ[R] F) :
    signBasis (Orientation.map ι A o) (b.map A) = signBasis o b := by
  rcases b.orientation_eq_or_eq_neg o with h | h
  · rw [h, ← b.orientation_map A, signBasis_orientation, signBasis_orientation]
  · rw [h, Orientation.map_neg, ← b.orientation_map A, signBasis_neg,
      signBasis_neg, signBasis_orientation, signBasis_orientation]

end Orientation

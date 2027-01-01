import Continuation.AdmissibleIntersectionForms.Standard
import Smoothability.Topology.OddIntersectionClassification

/-! The two sign blocks of an original odd integral intersection form. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
namespace Smoothability
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

private theorem constant_plus (n : ℕ) :
    integralSignedDiagonal n 0 = integralDiagonal (fun _ : Fin n => (1 : ℤ)) := by
  unfold integralSignedDiagonal
  congr 1
  funext i
  simp [signedDiagonalWeights]

private theorem constant_minus (n : ℕ) :
    integralSignedDiagonal 0 n = integralDiagonal (fun _ : Fin (0 + n) => (-1 : ℤ)) := by
  unfold integralSignedDiagonal
  congr 1

/-- The forms on the odd branch have nonempty positive and negative blocks taken
together. Either individual block may be empty. -/
theorem intersectionForm_signedDiagonal_of_odd
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (ho : ¬∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (hd : IsDefinite (intersectionForm u) → IsSignedStandard (intersectionForm u)) :
    ∃ p q : ℕ, 0 < p + q ∧ Nonempty ((intersectionForm u).IsometryEquiv
      (integralSignedDiagonal p q)) := by
  have hpq : ∃ p q : ℕ, Nonempty ((intersectionForm u).IsometryEquiv
      (integralSignedDiagonal p q)) := by
    by_cases hD : IsDefinite (intersectionForm u)
    · obtain ⟨n, ε, hε, ⟨e⟩⟩ := exists_constant_diagonal_of_signedStandard _ (hd hD)
      rcases Int.isUnit_iff.mp hε with rfl | rfl
      · exact ⟨n, 0, (constant_plus n).symm ▸ ⟨e.symm⟩⟩
      · refine ⟨0, n, ?_⟩
        rw [constant_minus, Nat.zero_add]
        exact ⟨e.symm⟩
    · obtain ⟨e⟩ := intersectionForm_signedDiagonal_of_odd_indefinite u hu hD ho
      exact ⟨_, _, ⟨e.symm⟩⟩
  obtain ⟨p, q, ⟨e⟩⟩ := hpq
  refine ⟨p, q, ?_, ⟨e⟩⟩
  by_contra! h
  have hempty : IsEmpty (Fin (p + q)) := Fin.isEmpty_iff.mpr (by omega)
  apply ho
  intro a
  have ha : e a = 0 := Subsingleton.elim _ _
  have hzero : a = 0 := e.injective (ha.trans e.map_zero.symm)
  rw [hzero, map_zero]
  exact ⟨0, by simp⟩

end Smoothability

import Continuation.GeometricModelSums.Invariants

/-! The oriented smooth geometric models for the even branch of the four-manifold criterion. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
namespace Smoothability.Realization.OrientedFourModel

/-- The negative-exceptional Kummer orientation has signature −16. Reverse it for sign +1. -/
def signedKummer (ε : ℤ) : OrientedFourModel := if ε = 1 then kummer.reverse else kummer

private theorem signedKummer_invariants (ε : ℤ) (hε : IsUnit ε) :
    Module.finrank ℤ (IntegralH2 (signedKummer ε).carrier) = 22 ∧
    intersectionSignature (signedKummer ε).fundamental (signedKummer ε).isFundamental = ε * 16 ∧
    ∀ a, Even (intersectionForm (signedKummer ε).fundamental a a) := by
  rcases Int.isUnit_iff.mp hε with rfl | rfl
  · simp only [signedKummer, one_mul]
    refine ⟨Kummer.surface_integralH2_finrank_twentyTwo, ?_, ?_⟩
    · change intersectionSignature (-Kummer.negativeExceptionalFundamentalClass) _ = 16
      simp only [intersectionSignature_neg _
        Kummer.negativeExceptionalFundamentalClass_isFundamental,
        Kummer.surface_negativeExceptional_signature, neg_neg]
    · exact (Smoothability.intersectionForm_even_iff kummer.fundamental kummer.reverse.fundamental
        kummer.isFundamental kummer.reverse.isFundamental).mpr
        Kummer.surface_integralIntersection_even
  · simp only [signedKummer, neg_one_mul]
    exact ⟨Kummer.surface_integralH2_finrank_twentyTwo,
      Kummer.surface_negativeExceptional_signature,
      Kummer.surface_integralIntersection_even⟩

/-- The model consists of exactly n Kummer surfaces with sign ε and r sphere products.
Only the empty list is represented by the geometric four-sphere. -/
def evenModel (ε : ℤ) : ℕ → ℕ → OrientedFourModel
  | 0, 0 => sphere
  | 0, r + 1 => appendCopies product product r
  | n + 1, r => appendCopies (appendCopies (signedKummer ε) (signedKummer ε) n) product r

/-- The actual integral singular cup form of the named oriented geometric sum has rank
22n+2r and signed signature ε·16n, and every integral square is even. -/
theorem evenModel_invariants (ε : ℤ) (hε : IsUnit ε) (n r : ℕ) :
    Module.finrank ℤ (IntegralH2 (evenModel ε n r).carrier) = 22 * n + 2 * r ∧
    intersectionSignature (evenModel ε n r).fundamental (evenModel ε n r).isFundamental =
      ε * (16 * n) ∧ ∀ a, Even (intersectionForm (evenModel ε n r).fundamental a a) := by
  have hp : Module.finrank ℤ (IntegralH2 product.carrier) = 2 := sphereProduct_integralH2_finrank
  have hσp : intersectionSignature product.fundamental product.isFundamental = 0 :=
    sphereProduct_intersectionSignature _ _
  have hep : ∀ a, Even (intersectionForm product.fundamental a a) :=
    sphereProduct_intersectionForm_even product.fundamental product.isFundamental
  obtain ⟨hk, hσk, hek⟩ := signedKummer_invariants ε hε
  cases n with
  | zero =>
    cases r with
    | zero =>
      simp only [evenModel, Nat.add_zero, Nat.cast_zero, mul_zero]
      refine ⟨sphere4_integralH2_finrank, sphere4_intersectionSignature _ _, ?_⟩
      intro a
      change Even (intersectionForm sphere.fundamental a a)
      have he : intersectionForm sphere.fundamental = 0 := sphere4_intersectionForm _
      rw [he]
      exact ⟨0, rfl⟩
    | succ r =>
      refine ⟨?_, ?_, appendCopies_even product product r hep hep⟩
      · rw [evenModel, appendCopies_finrank, hp]
        omega
      · rw [evenModel, appendCopies_signature, hσp, Nat.cast_zero]
        ring
  | succ n =>
    refine ⟨?_, ?_, appendCopies_even _ product r (appendCopies_even _ _ n hek hek) hep⟩
    · rw [evenModel, appendCopies_finrank, appendCopies_finrank, hk, hp]
      omega
    · rw [evenModel, appendCopies_signature, appendCopies_signature, hσk, hσp, Nat.cast_succ]
      ring

end Smoothability.Realization.OrientedFourModel

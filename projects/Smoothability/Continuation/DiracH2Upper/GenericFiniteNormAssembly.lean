import Continuation.DiracH2Upper.GenericOutputCoordinate

/-! Finite norm assembly with an abstract input carrier.  Each actual
application supplies its original output norm and coordinate estimates. -/
noncomputable section
namespace Smoothability.DiracH2Upper

/-- A global value bound and finitely many coordinate bounds control the
actual output size whenever that size is bounded by their sum. -/
theorem exists_finite_output_bound {S K : Type*} [Fintype K]
    (N H output base : S → ℝ) (coordinate : K → S → ℝ)
    (hHN : ∀ s, H s ≤ N s)
    (hbase : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, base s ≤ B * H s)
    (hcoordinate : ∀ k, ∃ B : ℝ, 0 ≤ B ∧ ∀ s, coordinate k s ≤ B * N s)
    (hrough : ∀ s, output s ≤ base s + ∑ k, coordinate k s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, output s ≤ C * N s := by
  classical
  obtain ⟨B₀, hB₀, hbase⟩ := hbase
  choose B hB hcoordinate using hcoordinate
  refine ⟨B₀ + ∑ k, B k,
    add_nonneg hB₀ (Finset.sum_nonneg (fun k _ => hB k)), ?_⟩
  intro s
  have hvalue := (hbase s).trans (mul_le_mul_of_nonneg_left (hHN s) hB₀)
  have hcoords := Finset.sum_le_sum (s := Finset.univ)
    (fun (k : K) _ => hcoordinate k s)
  exact (hrough s).trans
    ((add_le_add hvalue hcoords).trans_eq (by rw [add_mul, Finset.sum_mul]))

end Smoothability.DiracH2Upper

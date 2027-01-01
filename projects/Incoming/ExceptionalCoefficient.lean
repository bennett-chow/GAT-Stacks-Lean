/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted recovery of the exceptional coefficients from a cycle identity.
-/
import DiscrepancyExtension

/-! # Evaluating the discrepancy identity at an exceptional prime -/

noncomputable section
open AlgebraicGeometry
namespace MMPCheck.Projective

/-- At a listed prime, injectivity of the list leaves exactly one summand
in the discrepancy cycle, including when that coefficient is zero. -/
theorem exceptional_coefficient {M : Scheme.{0}} {δ : Type*} [Fintype δ]
    {z : δ → M} (hz : Function.Injective z) {KM P : AlgebraicCycle M ℤ}
    {ℓ : ℕ} {α : δ → ℝ}
    (hdisc : ∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ +
      ∑ j, Set.indicator {z j} (fun _ => α j) y) (i : δ) :
    α i = (KM (z i) : ℝ) - (P (z i) : ℝ) / ℓ := by
  classical
  have hs : ∑ j, Set.indicator {z j} (fun _ => α j) (z i) = α i := by
    rw [Finset.sum_eq_single i]
    · exact Set.indicator_of_mem (Set.mem_singleton _) _
    · intro j _ hj
      exact Set.indicator_of_notMem (fun h => hj (hz (Set.mem_singleton_iff.mp h).symm)) _
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [hdisc (z i), hs, add_sub_cancel_left]

end MMPCheck.Projective
end

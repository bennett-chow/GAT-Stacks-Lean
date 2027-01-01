/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowIdeal
import OriginalDiscFactorChartSources

/-! # Disjoint prime chain for the exceptional rank argument -/
noncomputable section
open scoped nonZeroDivisors
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- For any multiplicative set avoided by all linear
combinations of the entries, retain disjointness at the top
of the strict chain and produce both lifting elements. -/
def nativeDiscRowChainContract (x : ι → K) : Prop :=
  (∃ i, x i = 1) →
    ∀ S : Submonoid A, Disjoint (nativeDiscEntryIdeal A x : Set A) (S : Set A) →
      ∃ P q : Ideal A, P.IsPrime ∧ q.IsPrime ∧ ⊥ < P ∧ P < q ∧
        nativeDiscEntryIdeal A x ≤ q ∧ Disjoint (q : Set A) (S : Set A) ∧
        (∃ g ∈ P, g ≠ 0) ∧ ∃ d ∈ q, d ∉ P

/-- Choose the top prime without losing the nonvanishing
conditions needed for the projected coordinate functions. -/
theorem native_disc_row_chain [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [IsFractionRing A K] [Finite ι] (x : ι → K) : nativeDiscRowChainContract A x := by
  intro h S hS
  obtain ⟨q, hq, hb, hs⟩ := Ideal.exists_le_prime_disjoint (nativeDiscEntryIdeal A x) S hS
  obtain ⟨P, hp, hlt, hj, ⟨g, hg, hg'⟩, d, hd, hd'⟩ := native_disc_row_ideal A x h q hq hb
  have hgp := hj hg
  refine ⟨P, q, hp, hq, ?_, hlt, hb, hs, ⟨g, hgp, hg'⟩, d, hb hd, hd'⟩
  exact lt_of_le_not_ge bot_le (fun e => hg' (Ideal.mem_bot.mp (e hgp)))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_row_chain))

end DifferentialGeometry.PDE.RicciFlow
end

import IndexTheory.Index.OrbitDirectionKernelSplit
import Mathlib.Tactic.Linter

/-! Derive the phase model and its positive-orbit-first ordering from the
actual kernel equivalences. A numerical dimension drop is proved, not an
extra assumption on a quotient tangent model. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.PhaseModelDimension

open Module IndexTheory.Index

variable {E F S V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One actual transverse phase frame proves finite dimension and the exact
one-dimensional drop. The index permutation is the canonical sum ordering. -/
theorem of_equivalences
    (A : E →L[ℝ] F) (L : E →L[ℝ] ℝ) (w : E)
    (hw : A w = 0) (hL : L w ≠ 0)
    (e : S ≃L[ℝ] A.ker) (k : V ≃L[ℝ] (A.prod L).ker)
    {m : ℕ} (hdim : finrank ℝ S = m) :
    ∃ n : ℕ, ∃ _b : Basis (Fin n) ℝ V,
      ∃ σ : Fin 1 ⊕ Fin n ≃ Fin m,
        1 + n = m ∧ (∀ h : 1 + n = m, σ = finSumFinEquiv.trans (finCongr h)) := by
  let c : (ℝ × V) ≃L[ℝ] S :=
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr k).trans
      (OrbitDirectionKernelSplit.split A L w hw hL)).trans e.symm
  let j : V →L[ℝ] S := c.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ V)
  have hj : Function.Injective j := by
    intro v v' h
    exact (Prod.mk.inj (c.injective h)).2
  let : FiniteDimensional ℝ V := FiniteDimensional.of_injective j.toLinearMap hj
  have hm : 1 + finrank ℝ V = m := by
    simpa only [finrank_prod, finrank_self, hdim] using c.toLinearEquiv.finrank_eq
  refine ⟨finrank ℝ V, finBasis ℝ V, finSumFinEquiv.trans (finCongr hm), hm, ?_⟩
  intro h
  rfl

end IndexTheory.FredholmOrientation.PhaseModelDimension

#lint- only unusedArguments simpNF checkType synTaut

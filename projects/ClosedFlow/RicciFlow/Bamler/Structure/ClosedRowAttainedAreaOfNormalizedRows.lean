/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelectorStatement
import RicciFlow.Bamler.Structure.StrongSplittingPushforwardMass

/-! # Attained area on the Proposition 17.3 rows

Bamler III, arXiv:2009.03243v2, Proposition 17.3 (`Prop_eps_reg_codim_4_weaker`),
disk-free stopping-test selector. `ClosedRowAttainedAreaOfKernelMassStatement`
takes the central kernel mass as a hypothesis on rows that need not be almost
selfsimilar. On the actual Proposition 17.3 rows, `NormalizedTwoSplitRows`, which
carry almost selfsimilarity, the central mass is proved
(`NormalizedTwoSplitRows.exists_shift_square_sublevel_mass`), so the attained area
is bounded below on a tail without any mass hypothesis.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Attained area on normalized rows.** Normalized four-dimensional two-split rows,
with the same row hypotheses as the Proposition 17.3 path (`NormalizedTwoSplitRows`,
including almost selfsimilarity), have a potential cutoff `F₀` and a uniform positive
lower bound for the attained area on a tail. -/
def ClosedRowAttainedAreaOfNormalizedRowsStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 → ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∃ (F₀ : ℝ) (κ : ℝ≥0), 0 < κ ∧ ∀ᶠ i in atTop, (κ : ℝ≥0∞) ≤
    (volume.prod (volume.prod volume)) (closedRowAttainedSet (X i) (y i) F₀)

/-- The normalized-row variant from the kernel-mass conversion and the proved central
mass on shifted rows. -/
theorem closedRowAttainedAreaOfNormalizedRows_of_kernelMass
    (hK : ClosedRowAttainedAreaOfKernelMassStatement.{u, uE}) :
    ClosedRowAttainedAreaOfNormalizedRowsStatement.{u, uE} := by
  intro E _ _ _ hdim A X δ y h
  obtain ⟨F₀, m₀, hm₀, N, hN⟩ := h.exists_shift_square_sublevel_mass hdim
  have h' := h.shift N
  obtain ⟨κ, hκ, hev⟩ := hK E hdim A (fun i => X (i + N)) (fun i => δ (i + N))
    (fun i => y (i + N)) h'.time_eq h'.tolerance_pos h'.tolerance_tendsto h'.kernel_start
    h'.regular h'.entropy h'.split h'.static F₀ m₀ hm₀ hN
  refine ⟨F₀, κ, hκ, ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine eventually_atTop.mpr ⟨M + N, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + N := ⟨i - N, by omega⟩
  exact hM k (by omega)

end RicciFlow.Bamler.Structure

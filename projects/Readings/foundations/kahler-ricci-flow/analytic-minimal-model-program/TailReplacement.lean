/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularReplacement
import RicciFlow.Analysis.Elliptic.ImplicitGrid
import RicciFlow.Analysis.Elliptic.AffineStart

/-! # Restart at any node beyond a common cutoff -/

open Real Set
open scoped ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : X → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean Y}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {τ μ : Measure X}
  {R : X → ℝ} {b : ℝ}

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
  [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E] {N : ℕ} {t : ℕ → ℝ}
  {K : Type*} [TopologicalSpace K] {q : X → K} {g ψ : X → ℝ} {M L T l : ℝ}
  {F D : ℝ × X → ℝ} {u : ℕ → X → ℝ}

/-- Use the same scaled pole for every qualifying tail, including
the tail of length zero. No regularity of the initial node is needed. -/
theorem HasInteriorSteps.after (data : C.HasInteriorSteps B b E A τ μ R P m)
    (flow : C.HasAffineStart B b R q g F D ψ M)
    (grid : IsImplicitGrid μ g T P m N t u) (stop : T < b)
    (bound : ∀ j ≤ N, ∀ x, |u j x| ≤ L)
    (hl : 0 < l) {k : ℕ} (hk : k ≤ N) (cut : l ≤ t k) :
    HasRegularRestarts μ n b (max M (L + 1)) F D (fun y => l / b * ψ y) (N - k)
      (fun j => t (k + j)) (fun j => u (k + j)) := by
  have start : u k ∈ P (t k) := by
    cases k with
    | zero => exact ((hl.trans_le cut).ne grid.start.symm).elim
    | succ j => exact (grid.solve j hk).1
  have mono := (strictMonoOn_Iic_of_lt_succ grid.inc).monotoneOn
  have high (j) (hj : j ≤ N) : t j < b :=
    ((mono hj (mem_Iic.mpr le_rfl) hj).trans grid.stop).trans_lt stop
  have pl := flow.pole.scale flow.initial flow.last hl ⟨cut, (high k hk).le⟩
  have ord (j : ℕ) (hj : j ≤ N - k) : k + j ≤ N := by omega
  refine data.replacements flow.equation flow.recenter pl ?_ ?_ start ?_
    (fun j hj => bound _ (ord j hj)) ((show L < L + 1 by linarith).trans_le (le_max_right _ _))
  · intro j hj
    exact ⟨(hl.trans_le cut).trans_le (mono hk (ord j hj) (Nat.le_add_right _ _)),
      high _ (ord j hj)⟩
  · intro j hj
    exact grid.inc (k + j) (by omega)
  · intro j hj
    exact grid.solve (k + j) (by omega)

end MeasureTheory.RegularMassChart

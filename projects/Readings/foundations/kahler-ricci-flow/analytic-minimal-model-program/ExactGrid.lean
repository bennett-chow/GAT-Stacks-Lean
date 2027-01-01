/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ExactNodes
import RicciFlow.Analysis.Elliptic.ImplicitGrid

/-! # Constructing the actual implicit grid -/

open Real Set

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : X → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean Y}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {τ μ : Measure X}
  {R : X → ℝ} {b : ℝ}

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
  [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] {g H : X → ℝ} {T : ℝ} {N : ℕ} {t : ℕ → ℝ}

/-- Existence and uniqueness up to the last prescribed node. Values
of a sequence after that node are arbitrary. The only requirement
on the affine path is membership in the positive-time classes. -/
theorem HasInteriorSteps.grid (data : C.HasInteriorSteps B b E A τ μ R P m)
    (mg : Measurable g) (adm : ∀ s ∈ Ioc 0 T, (fun x => g x + s * H x) ∈ P s)
    (stop : T < b) (zero : t 0 = 0) (last : t N ≤ T) (inc : ∀ j < N, t j < t (j + 1)) :
    ∃ u, IsImplicitGrid μ g T P m N t u ∧
      ∀ v, IsImplicitGrid μ g T P m N t v → EqOn v u (Iic N) := by
  have mono := strictMonoOn_Iic_of_lt_succ inc
  have pos (j : ℕ) (hj : j < N) : 0 < t (j + 1) :=
    zero ▸ mono (Nat.zero_le N) hj (Nat.succ_pos _)
  have high (j) (hj : j ≤ N) : t j ≤ T :=
    (mono.monotoneOn hj (mem_Iic.mpr le_rfl) hj).trans last
  let S (j : ℕ) := {a : X → ℝ // j ≤ N → (j = 0 → a = g) ∧ (0 < j → a ∈ P (t j))}
  have nextNode (j : ℕ) (a : S j) : ∃ u : S (j + 1), j < N →
      SolvesExponentialStep (P (t (j + 1))) (m (t (j + 1))) μ
        (t (j + 1) - t j) a.val u.val := by
    by_cases hj : j < N
    · have ht := high (j + 1) hj
      have solve : ∃! v, SolvesExponentialStep (P (t (j + 1))) (m (t (j + 1))) μ
          (t (j + 1) - t j) a.val v := by
        cases j with
        | zero =>
          rw [(a.property hj.le).1 rfl, zero, sub_zero]
          exact data.first (pos _ hj) (ht.trans_lt stop) mg
            (H := H) (fun s hs => adm _ ⟨hs.1, hs.2.trans ht⟩)
        | succ j =>
          exact data.positive (pos j hj.le) (inc _ hj) (ht.trans_lt stop)
            ((a.property hj.le).2 (Nat.succ_pos _))
      obtain ⟨v, step, _⟩ := solve
      exact ⟨⟨v, fun _ => ⟨fun h => (Nat.succ_ne_zero _ h).elim, fun _ => step.1⟩⟩, fun _ => step⟩
    exact ⟨⟨0, fun h => (hj h).elim⟩, fun h => (hj h).elim⟩
  choose nextStep spec using nextNode
  let path : ∀ j, S j := Nat.rec ⟨g, fun _ => ⟨fun _ => rfl, fun h => (lt_irrefl _ h).elim⟩⟩
    nextStep
  let u (j : ℕ) := (path j).val
  have grid : IsImplicitGrid μ g T P m N t u :=
    ⟨zero, last, rfl, inc, fun j hj => spec j (path j) hj⟩
  refine ⟨u, grid, fun v hv j hj => ?_⟩
  change j ≤ N at hj
  induction j with
  | zero => exact hv.init.trans grid.init.symm
  | succ j ih =>
    have fixed (k : ℕ) (hk : k < N) :=
      (data.model _ ⟨pos k hk, (high _ hk).trans_lt stop⟩).disks.moments.fixed
    have meas : Measurable (u j) := by
      cases j with
      | zero => exact mg
      | succ k =>
        have le := Nat.le_of_succ_le hj
        exact ((fixed k le).continuous _ (grid.solve k le).1).measurable
    have other := hv.solve j hj
    rw [ih (Nat.le_of_succ_le hj)] at other
    exact other.unique (grid.solve j hj) (fixed j hj) (sub_pos.mpr (inc _ hj)) meas

end MeasureTheory.RegularMassChart

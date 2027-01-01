/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularTrajectory
import RicciFlow.Analysis.Elliptic.ProfileMesh

/-! # Short regular equations from convexity of the admissible family -/

open Real Set

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : X → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean Y}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {τ μ : Measure X}
  {R : X → ℝ} {b : ℝ}

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
  [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E] {T : ℝ}

/-- A segment from the old value to the zero potential in the
new class lies in the moving family. Its interior starts at positive
times even when the old value belongs to the degenerate initial class. -/
theorem HasInteriorSteps.short (data : C.HasInteriorSteps B b E A τ μ R P m)
    (classes : Convex ℝ {p : ℝ × (X → ℝ) | p.1 ∈ Icc 0 T ∧ p.2 ∈ P p.1})
    {r t : ℝ} {g : X → ℝ} (hr : 0 ≤ r) (lt : r < t) (last : t ≤ T) (stop : T < b)
    (mem : g ∈ P r) (zero : (0 : X → ℝ) ∈ P t) :
    HasShortSolutions (P t) (m t) μ (t - r) g
      (fun _ _ v => v ∈ (C.atTime B t).regularOutputs (A t)) := by
  intro d hd half
  let s := (1 - d) * r + d * t
  have gap := sub_pos.mpr lt
  have one : 0 < 1 - d := by linarith
  have pos : 0 < s := add_pos_of_nonneg_of_pos (mul_nonneg one.le hr)
    (mul_pos hd (hr.trans_lt lt))
  have ht : t - s = (1 - d) * (t - r) := by unfold s; ring
  have st := sub_pos.mp (ht.symm ▸ mul_pos one gap : 0 < t - s)
  have hb := last.trans_lt stop
  have input : (fun x => (1 - d) * g x) ∈ P s := by
    have h := classes (x := (r, g)) (y := (t, 0))
      ⟨⟨hr, lt.le.trans last⟩, mem⟩ ⟨⟨hr.trans lt.le, last⟩, zero⟩ one.le hd.le
      (show 1 - d + d = 1 by ring)
    have h := h.2
    change (1 - d) • g + d • (0 : X → ℝ) ∈ P s at h
    rw [smul_zero, add_zero] at h
    exact h
  have old := data.model s ⟨pos, st.trans hb⟩
  obtain ⟨a, ⟨sm, f, cf, rep, strict⟩, adm, close⟩ := old.approximate_input input hd
  rw [rep] at sm
  have inside : t ∈ Ioo 0 b := ⟨hr.trans_lt lt, hb⟩
  obtain ⟨v, sol, out, _⟩ := (data.approximate s t pos st hb f cf strict sm).regular_step
    (data.model _ inside) (data.frame _ inside) (sub_pos.mpr st) cf
  change a = f ∘ (C.atTime B t).inclusion at rep
  rw [ht, ← rep] at sol
  exact ⟨a, v, old.disks.moments.fixed.continuous _ adm,
    fun x => (abs_sub_comm _ _).trans_le (close x), sol, out⟩

end MeasureTheory.RegularMassChart

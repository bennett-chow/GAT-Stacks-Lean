/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import CentralMeshInputs

/-! # The weak starting face followed by strict regular elliptic solves -/

noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology ENNReal ContDiff ComplexOrder

namespace MMPCheck.Projective

variable {G S I E : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [SigmaCompactSpace G] [TopologicalSpace S] [MeasurableSpace S]
  [CompactSpace S] [T2Space S] [BorelSpace S] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

variable {C : RegularMassChart G S n} {B : G → Matrix (Fin n) (Fin n) ℂ}
  {A : ℝ → I → LeviMean S} {σ μ : Measure G} [μ.IsOpenPosMeasure] {r : G → ℝ}
  {P : ℝ → Set (G → ℝ)} {m : ℝ → (G → ℝ) → Measure G}
  {T b : ℝ} {F D : ℝ → G → ℝ}

/-- The first step uses the given continuous old input with its own
approximation. The strict trajectory only starts at the first positive node. -/
theorem regular_grid (stop : T < b) (steps : C.HasInteriorSteps B b E A σ μ r P m)
    {f : S → ℝ} (cf : Continuous f) {u₀ : G → ℝ} (rep : u₀ = f ∘ C.inclusion)
    (entry : ∀ s ∈ Ioc 0 T, (C.atTime B s).HasInteriorApproximation (A s) σ μ s f)
    (N : ℕ) (s : ℕ → ℝ) (zero : s 0 = 0) (inc : StrictMono s) (last : s (N + 1) ≤ T) :
    ∃ u, IsImplicitGrid μ u₀ T P m (N + 1) s u := by
  have times (j) (hj : j ≤ N) : s (j + 1) ∈ Ioc 0 T :=
    ⟨zero ▸ inc (Nat.succ_pos j), (inc.monotone (Nat.succ_le_succ hj)).trans last⟩
  have inside (j) (hj : j ≤ N) : s (j + 1) ∈ Ioo 0 b :=
    ⟨(times j hj).1, (times j hj).2.trans_lt stop⟩
  have h₁ := times 0 (Nat.zero_le N)
  have h₂ := inside 0 (Nat.zero_le N)
  obtain ⟨w, sol, reg, _⟩ := (entry _ h₁).regular_step
    (steps.model _ h₂) (steps.frame _ h₂) h₁.1 cf
  obtain ⟨v, init, tail⟩ := steps.trajectory (t := fun j => s (j + 1)) inside
    (fun j _ => inc (Nat.lt_succ_self _)) (w := w) ⟨reg.1, reg.2.2⟩
  let u : ℕ → G → ℝ := fun j => Nat.casesOn j u₀ v
  refine ⟨u, zero, last, rfl, fun j _ => inc (Nat.lt_succ_self _), ?_⟩
  intro j hj
  cases j with
  | zero =>
    change SolvesExponentialStep _ _ _ _ u₀ (v 0)
    rw [init, zero, sub_zero, rep]
    exact sol
  | succ j => exact (tail j (Nat.lt_of_succ_lt_succ hj)).1

end MMPCheck.Projective
end

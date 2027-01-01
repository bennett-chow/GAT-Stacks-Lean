/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularTrajectory
import RicciFlow.Analysis.Elliptic.EndpointPole
import RicciFlow.Analysis.Elliptic.RegularRestart

/-! # Regular replacements at a positive node -/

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

/-- The error budget is spent only at the starting node. The same
mass comparison propagates it through the entire tail. The bound
for the comparison grid may be any strict enlargement of the old one. -/
theorem HasInteriorSteps.replacements (data : C.HasInteriorSteps B b E A τ μ R P m)
    {F D : ℝ × X → ℝ} {ℓ : X → ℝ} {u : ℕ → X → ℝ} {M L : ℝ}
    (eq : C.HasAffineEquation B b R F D) (recen : C.HasRecentering)
    (pole : (C.atTime B (t 0)).IsChartPole ℓ)
    (inside : ∀ j ≤ N, t j ∈ Ioo 0 b) (inc : ∀ j < N, t j < t (j + 1))
    (start : u 0 ∈ P (t 0))
    (solve : ∀ j < N, SolvesExponentialStep (P (t (j + 1))) (m (t (j + 1))) μ
      (t (j + 1) - t j) (u j) (u (j + 1)))
    (bound : ∀ j ≤ N, ∀ x, |u j x| ≤ M) (more : M < L) :
    HasRegularRestarts μ n b L F D ℓ N t u := by
  intro δ hd
  have h := lt_min hd (sub_pos.mpr more)
  obtain ⟨w, hw, mem, near⟩ :=
    (data.model _ (inside 0 (Nat.zero_le N))).approximate_input start h
  obtain ⟨v, zero, reg⟩ := data.trajectory inside inc hw
  have close (x : X) : |u 0 x - v 0 x| ≤ min δ (L - M) := by rw [zero]; exact near x
  have fixed (j : ℕ) (hj : j ≤ N) := (data.model _ (inside j hj)).disks.moments.fixed
  have cv (j : ℕ) (hj : j ≤ N) : Continuous (v j) := by
    apply (fixed j hj).continuous
    cases j with
    | zero => rwa [zero]
    | succ i => exact (reg i hj).1.1
  have same : ShareImplicitSteps μ N t u v := by
    intro j hj
    refine ⟨?_, (cv j hj.le).measurable, _, _, fixed (j + 1) hj, solve j hj, (reg j hj).1⟩
    apply Continuous.measurable
    apply (fixed j hj.le).continuous
    cases j with
    | zero => exact start
    | succ i => exact (solve i hj.le).1
  refine ⟨v, same, fun x => (close x).trans (min_le_left _ _), cv, ?_, ?_⟩
  · intro j hj x
    have err := (same.contract inc close j hj x).trans (min_le_right _ _)
    have size := bound j hj x
    rw [abs_le] at err size ⊢
    constructor <;> linarith
  intro j hj
  obtain ⟨_, out, speed⟩ := reg j hj
  exact eq.timeStep recen pole.smooth pole.positive out.1 out.2.1 speed

end MeasureTheory.RegularMassChart

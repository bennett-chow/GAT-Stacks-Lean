/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing comparison.
-/
import RicciFlow.Analysis.Elliptic.RegularTrajectory
import RicciFlow.Analysis.Elliptic.ImplicitGrid

/-! # The elliptic regularity of the actual central nodes

For a step from the initial datum we use its own elliptic approximation.
Every later step starts from a strict regular input. Uniqueness identifies
the solutions with the nodes already chosen by the strip construction.
-/

open Set Real MeasureTheory
open scoped ContDiff

namespace MMPCheck

/-- The first-step estimates concern the single central datum. Their
constants may depend on the target time. All later steps use the usual
interior estimates, and no uniform derivative bound in the mesh is used. -/
theorem central_regular_nodes
    {G S I E : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [SigmaCompactSpace G] [TopologicalSpace S] [MeasurableSpace S] [CompactSpace S]
    [T2Space S] [BorelSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {C : RegularMassChart G S n}
    {B : G → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean S}
    {P : ℝ → Set (G → ℝ)} {m : ℝ → (G → ℝ) → Measure G} {σ μ : Measure G}
    [μ.IsOpenPosMeasure] {R g : G → ℝ} {T b : ℝ}
    (stop : T < b) (data : C.HasInteriorSteps B b E A σ μ R P m)
    (entry : ∃ f : S → ℝ, Continuous f ∧ g = f ∘ C.inclusion ∧
      ∀ r ∈ Ioc 0 T, (C.atTime B r).HasInteriorApproximation (A r) σ μ r f)
    {N : ℕ} {s : ℕ → ℝ} {u : ℕ → G → ℝ}
    (grid : IsImplicitGrid μ g T P m N s u) :
    ∀ j < N, u (j + 1) ∈ (C.atTime B (s (j + 1))).regularOutputs (A (s (j + 1))) ∧
      ∀ x, u (j + 1) x - u j x =
        (s (j + 1) - s j) * (C.atTime B (s (j + 1))).volumeSpeed R (u (j + 1)) x := by
  have run (j : ℕ) (hj : j < N) (f : S → ℝ) (cf : Continuous f)
      (rep : u j = f ∘ C.inclusion)
      (step : (C.atTime B (s (j + 1))).HasInteriorApproximation (A (s (j + 1))) σ μ
        (s (j + 1) - s j) f) :
      u (j + 1) ∈ (C.atTime B (s (j + 1))).regularOutputs (A (s (j + 1))) ∧
        ∀ x, u (j + 1) x - u j x =
          (s (j + 1) - s j) * (C.atTime B (s (j + 1))).volumeSpeed R (u (j + 1)) x := by
    have time := grid.time hj
    have inside : s (j + 1) ∈ Ioo 0 b := ⟨time.1, time.2.trans_lt stop⟩
    have model := data.model _ inside
    have pos := sub_pos.mpr (grid.inc _ hj)
    obtain ⟨v, sol, reg, speed⟩ := step.regular_step model (data.frame _ inside) pos cf
    have old := grid.solve _ hj
    rw [rep] at old
    have same := old.unique sol model.disks.moments.fixed pos
      (cf.comp model.inducing.continuous).measurable
    rw [same, rep]
    exact ⟨reg, speed⟩
  intro j hj
  induction j with
  | zero =>
    obtain ⟨f, cf, rep, step⟩ := entry
    refine run 0 hj f cf (grid.init.trans rep) ?_
    rw [grid.start, sub_zero]
    exact step _ (grid.time hj)
  | succ j ih =>
    have prev := Nat.lt_of_succ_lt hj
    obtain ⟨⟨sm, _, f, cf, rep, strict⟩, _⟩ := ih prev
    rw [rep] at sm
    refine run (j + 1) hj f cf rep ?_
    exact data.approximate _ _ (grid.time prev).1 (grid.inc _ hj)
      ((grid.time hj).2.trans_lt stop) f cf strict sm

end MMPCheck

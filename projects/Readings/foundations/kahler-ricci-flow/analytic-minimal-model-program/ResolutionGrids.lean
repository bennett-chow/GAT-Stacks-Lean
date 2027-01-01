/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.TailReplacement
import RicciFlow.Analysis.Elliptic.GridBarriers
import RicciFlow.Analysis.Elliptic.CentralGrid

/-! # Identification from approximating elliptic equations -/

open Filter Real Set

namespace MeasureTheory

variable {X K Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace K]
  [TopologicalSpace Y] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {n : ℕ} {q : X → K} {g : X → ℝ} {F D : ℝ × X → ℝ} {T b : ℝ}
  {N : ℕ → ℕ} {t : ℕ → ℕ → ℝ} {u : ℕ → ℕ → X → ℝ}

/-- The numerical input is a refining family of actual implicit grids.
The geometric data involve only classes, the prescribed solution,
submeans and one-step approximations, with no comparison grids. -/
def HasResolutionGrids (Y I E : Type*) [TopologicalSpace Y] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X) (n : ℕ) (q : X → K)
    (g : X → ℝ) (T b : ℝ) (F D : ℝ × X → ℝ)
    (N : ℕ → ℕ) (t : ℕ → ℕ → ℝ) (u : ℕ → ℕ → X → ℝ) : Prop :=
  ∃ (C : RegularMassChart X Y n) (B : X → Matrix (Fin n) (Fin n) ℂ)
    (A : ℝ → I → LeviMean Y) (τ ρ : Measure X) (R ψ : X → ℝ) (M : ℝ)
    (P : ℝ → Set (X → ℝ)) (m : ℝ → (X → ℝ) → Measure X),
    T < b ∧ C.HasAffineStart B b R q g F D ψ M ∧ C.HasInteriorSteps B b E A τ μ R P m ∧
    HasClassBarriers μ n g T P m ∧ IsFiniteMeasure ρ ∧ ρ ≪ μ ∧
    HasCorrectedMeans (positiveNodeFilter N t) q ρ (fun p _ => u p.1 p.2) ∧
    (∀ i, IsImplicitGrid μ g T P m (N i) (t i) (u i)) ∧
    ∀ h : ℝ, 0 < h → ∀ᶠ i in atTop, ∀ j < N i, t i (j + 1) - t i j < h

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace K] [CompactSpace Y]
  [T2Space Y] [BorelSpace Y] [FiniteDimensional ℝ E] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Recover both trace arguments, the common pole and the regular
comparison grids. Integrability follows separately at each node from
a continuous extension to a compact space. -/
theorem HasResolutionGrids.central (data : HasResolutionGrids Y I E μ n q g T b F D N t u) :
    HasCentralGrids μ n q g T b F D N t u ∧ HasMeasureStart n q g b F D := by
  obtain ⟨C, B, A, τ, ρ, R, ψ, M, P, m, stop, flow, steps, bars, fin, ac, means, grid,
    mesh⟩ := data
  have model (s : ℝ) (hs : s ∈ Ioc 0 T) :=
    steps.model s ⟨hs.1, hs.2.trans_lt stop⟩
  have int (i j : ℕ) (hj : j ≤ N i) : Integrable (u i j) μ := by
    cases j with
    | zero =>
      obtain ⟨f, cf, rep⟩ := flow.values
      obtain ⟨J, hJ⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
      rw [(grid i).init, rep]
      exact Integrable.of_bound (cf.comp flow.continuous).aestronglyMeasurable J
        (Eventually.of_forall fun x => hJ (q x) (mem_univ _))
    | succ j =>
      have h := model _ ((grid i).time hj)
      obtain ⟨f, cf, rep, _⟩ := (h.admissible _).mp ((grid i).solve j hj).1
      obtain ⟨J, hJ⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
      rw [rep]
      exact Integrable.of_bound (cf.comp h.inducing.continuous).aestronglyMeasurable J
        (Eventually.of_forall fun x => hJ (C.inclusion x) (mem_univ _))
  obtain ⟨initial, L, bound⟩ := bars.control (fun s hs => (model s hs).disks.moments.fixed)
    grid int flow.continuous flow.values ac means
  refine ⟨⟨stop, flow.regular, initial, ?_, ?_⟩, flow.measure⟩
  · intro h hh
    exact (mesh h hh).mono fun i hi => ⟨(grid i).start, (grid i).stop,
      fun j hj => ⟨(grid i).inc j hj, hi j hj⟩⟩
  intro l hl
  have pl := flow.pole.scale flow.initial flow.last hl.1 (a := l)
    ⟨le_rfl, (hl.2.trans stop).le⟩
  refine ⟨_, max M (L + 1), pl.continuous, pl.nonpos, pl.compact, ?_, ?_⟩
  · exact fun s hs x => (flow.bound s hs x).trans (le_max_left _ _)
  exact Eventually.of_forall fun i k hk cut =>
    steps.after flow (grid i) stop (bound i) hl.1 hk cut

/-- All nodes on a compact regular set above any positive cutoff
converge to the prescribed values, uniformly in the choice of node. -/
theorem HasResolutionGrids.uniform (data : HasResolutionGrids Y I E μ n q g T b F D N t u)
    {S : Set X} (hs : IsCompact S) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j ≤ N i, a ≤ t i j →
      ∀ x ∈ S, |u i j x - F (t i j, x)| ≤ ε := by
  obtain ⟨grids, start⟩ := data.central
  exact grids.uniform (start.uniform grids.regular) hs ha he

end MeasureTheory

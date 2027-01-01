/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ExactGrid
import RicciFlow.Analysis.Elliptic.ResolutionGrids

/-! # Constructing the central grids and identifying their limit -/

open Real Set Filter
open scoped Topology

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : X → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean Y}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {τ μ : Measure X}
  {R : X → ℝ} {b : ℝ}

variable {g ψ : X → ℝ} {T M : ℝ} {K : Type*} [TopologicalSpace K] {q : X → K}
  {ρ : Measure X} [IsFiniteMeasure ρ]
  {F D : ℝ × X → ℝ} {N : ℕ → ℕ} {t : ℕ → ℕ → ℝ}

/-- Restrict the class submeans to any collection of actual grids.
The argument only sees the positive nodes, regardless of the way
their solutions were constructed. -/
theorem HasInteriorSteps.of_implicit_grids (data : C.HasInteriorSteps B b E A τ μ R P m)
    (flow : C.HasAffineStart B b R q g F D ψ M) (bars : HasClassBarriers μ n g T P m)
    (ac : ρ ≪ μ) (means : HasCorrectedMeans
      (comap Prod.fst (𝓝[>] (0 : ℝ)) ⊓ 𝓟 {p : ℝ × (X → ℝ) | p.2 ∈ P p.1}) q ρ
      (fun p _ => p.2))
    (stop : T < b)
    {u : ℕ → ℕ → X → ℝ} (grids : ∀ i, IsImplicitGrid μ g T P m (N i) (t i) (u i))
    (mesh : ∀ h : ℝ, 0 < h → ∀ᶠ i in atTop, ∀ j < N i, t i (j + 1) - t i j < h) :
    HasResolutionGrids Y I E μ n q g T b F D N t u := by
  refine ⟨C, B, A, τ, ρ, R, ψ, M, P, m, stop, flow, data, bars, inferInstance, ac, ?_,
    grids, mesh⟩
  intro y
  obtain ⟨φ, cφ, patches⟩ := means y
  refine ⟨φ, cφ, fun O ho => ?_⟩
  obtain ⟨W, hw, c, hc, localMeans⟩ := patches O ho
  refine ⟨W, hw, c, hc, ?_⟩
  rw [eventually_inf_principal, eventually_comap] at localMeans
  rw [positiveNodeFilter, eventually_inf_principal]
  have tend : Tendsto (Function.uncurry t) (comap (Function.uncurry t) (𝓝[>] 0))
      (𝓝[>] 0) := tendsto_comap
  filter_upwards [tend.eventually localMeans, tend.eventually self_mem_nhdsWithin] with z hz pos
  obtain ⟨i, j⟩ := z
  intro hj
  change j ≤ N i at hj
  change 0 < t i j at pos
  apply hz (t i j, u i j) rfl
  cases j with
  | zero => exact (pos.ne (grids i).start.symm).elim
  | succ j => exact ((grids i).solve j hj).1

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
  [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] [CompactSpace K] [IsFiniteMeasure μ]

/-- Given just the times, construct the unique nodes and identify
the limit. The submean hypothesis concerns the positive-time classes
near zero and can be checked before any trajectory is chosen. -/
theorem HasInteriorSteps.convergent_grids (data : C.HasInteriorSteps B b E A τ μ R P m)
    (flow : C.HasAffineStart B b R q g F D ψ M) (bars : HasClassBarriers μ n g T P m)
    (ac : ρ ≪ μ) (means : HasCorrectedMeans
      (comap Prod.fst (𝓝[>] (0 : ℝ)) ⊓ 𝓟 {p : ℝ × (X → ℝ) | p.2 ∈ P p.1}) q ρ
      (fun p _ => p.2))
    (stop : T < b) (zero : ∀ i, t i 0 = 0) (last : ∀ i, t i (N i) ≤ T)
    (inc : ∀ i j, j < N i → t i j < t i (j + 1))
    (mesh : ∀ h : ℝ, 0 < h → ∀ᶠ i in atTop, ∀ j < N i, t i (j + 1) - t i j < h) :
    ∃ u : ℕ → ℕ → X → ℝ,
      (∀ i, IsImplicitGrid μ g T P m (N i) (t i) (u i) ∧
        ∀ v, IsImplicitGrid μ g T P m (N i) (t i) v → EqOn v (u i) (Iic (N i))) ∧
      ∀ S : Set X, IsCompact S → ∀ a ε : ℝ, 0 < a → 0 < ε →
        ∀ᶠ i in atTop, ∀ j ≤ N i, a ≤ t i j →
          ∀ x ∈ S, |u i j x - F (t i j, x)| ≤ ε := by
  obtain ⟨f, cf, rep⟩ := flow.values
  have mg : Measurable g := by rw [rep]; exact (cf.comp flow.continuous).measurable
  obtain ⟨H, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := id bars
  choose u hu using fun i => data.grid mg (H := H) (fun s hs => (law s hs).1) stop
    (zero i) (last i) (inc i)
  have grids := data.of_implicit_grids flow bars ac means stop (fun i => (hu i).1) mesh
  exact ⟨u, hu, fun _ hs _ _ ha he => grids.uniform hs ha he⟩

end MeasureTheory.RegularMassChart

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StripGrid
import RicciFlow.Analysis.Elliptic.MovingNodes
import RicciFlow.Analysis.Elliptic.ConvergentGrids

/-! # Identifying the central slice of a continuous strip iteration -/

open Real Set Filter
open scoped Topology

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : X → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean Y}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {τ μ : Measure X}
  {R : X → ℝ} {b : ℝ}

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
  [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E]
  {T d : ℝ} {g : X → ℝ → ℝ}
  {K : Type*} [TopologicalSpace K] [CompactSpace K] {q : X → K} {ψ : X → ℝ}
  {ρ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] {M : ℝ}
  {F D : ℝ × X → ℝ} {N : ℕ → ℕ} {t : ℕ → ℕ → ℝ}

variable {Z H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]
  {ν : Measure H} {U : Z → Set H} {L : ℝ} {J : H →L[ℝ] H} {ι : Z → H → X}
  {β : ℕ → ℕ → Z → H → H → ℝ}

/-- Each strip step has to use the designated mass equation. Then
the continuous profiles with vertical charts have the prescribed
central limit even at moving positive observation nodes. -/
theorem HasInteriorSteps.strip_limit (data : C.HasInteriorSteps B b E A τ μ R P m)
    (start : ∀ i, IsStripFamily ν U d L J (β i 0) ι C.inclusion g)
    (advance : ∀ i, ∀ j < N i, ∀ v, IsStripFamily ν U d L J (β i j) ι C.inclusion v →
      ∃ u, HasProfileStep Y n d v u ∧ IsStripFamily ν U d L J (β i (j + 1)) ι C.inclusion u ∧
        ∀ r, SolvesExponentialStep (P (t i (j + 1))) (m (t i (j + 1))) μ
          (t i (j + 1) - t i j) (fun x => v x r) (fun x => u x r))
    (ho : ∀ z, IsOpen (U z))
    (covers : ∀ i, ∀ j ≤ N i, ∀ x, ∃ z y, y ∈ U z ∧ ι z y = x ∧ β i j z y 0 = 0)
    (flow : C.HasAffineStart B b R q (fun x => g x 0) F D ψ M)
    (bars : HasClassBarriers μ n (fun x => g x 0) T P m)
    (ac : ρ ≪ μ) (means : HasCorrectedMeans
      (comap Prod.fst (𝓝[>] (0 : ℝ)) ⊓ 𝓟 {p : ℝ × (X → ℝ) | p.2 ∈ P p.1}) q ρ
      (fun p _ => p.2))
    (stop : T < b) (zero : ∀ i, t i 0 = 0) (last : ∀ i, t i (N i) ≤ T)
    (inc : ∀ i j, j < N i → t i j < t i (j + 1))
    (mesh : ∀ h : ℝ, 0 < h → ∀ᶠ i in atTop, ∀ j < N i, t i (j + 1) - t i j < h) :
    ∃ V : ℕ → ℕ → X → ℝ → ℝ,
      (∀ i, ∀ j ≤ N i, IsStripFamily ν U d L J (β i j) ι C.inclusion (V i j) ∧
        IsProfileMesh Y n d g (V i j) ∧ Continuous (Function.uncurry (V i j)) ∧
        HasVerticalCharts ν d (V i j)) ∧
      (∀ i r, IsImplicitGrid μ (fun x => g x r) T P m (N i) (t i) (fun j x => V i j x r)) ∧
      HasResolutionGrids Y I E μ n q (fun x => g x 0) T b F D N t (fun i j x => V i j x 0) ∧
      ∀ j : ℕ → ℕ, (∀ᶠ i in atTop, j i ≤ N i) → ∀ a : ℝ, 0 < a →
        Tendsto (fun i => t i (j i)) atTop (𝓝 a) → ∀ S : Set X, IsCompact S →
        TendstoUniformlyOn (fun i x => V i (j i) x 0) (fun x => F (a, x)) atTop S := by
  choose V hV using fun i =>
    (start i).implicit_grid (zero i) (last i) (inc i) (advance i)
  have grids := data.of_implicit_grids flow bars ac means stop (fun i => (hV i).2.2 0) mesh
  refine ⟨V, ?_, fun i => (hV i).2.2, grids, ?_⟩
  · intro i j hj
    have family := (hV i).1 j hj
    have incl := (data.model (b / 2)
      ⟨half_pos flow.duration, half_lt_self flow.duration⟩).inducing.continuous
    exact ⟨family, (hV i).2.1 j hj, family.continuous incl, family.vertical ho (covers i j hj)⟩
  intro j hj a ha lim S hs
  obtain ⟨central, trace⟩ := grids.central
  exact central.moving (trace.uniform central.regular) hj lim ha hs

end MeasureTheory.RegularMassChart

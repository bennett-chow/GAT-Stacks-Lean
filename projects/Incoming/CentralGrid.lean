/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the central implicit grid comparison.
-/
import CentralSecant
import RicciFlow.Analysis.Elliptic.ImplicitSolution

/-! # Upper comparison on the central nodes of the outgoing strip

The functions v are the actual scalar speeds. They determine the mass of
the prescribed potential. They need only be derivatives almost everywhere
for the reference measure. All step comparisons are pointwise.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace MMPCheck

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The prescribed scalar equation gives the exact old value for which
the solution at t would be one implicit step. -/
theorem central_old_input {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
    {h : ℝ} (hh : 0 < h) {F v : X → ℝ} (hf : F ∈ P)
    (hm : m F = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (v x / 2)))) :
    SolvesExponentialStep P m μ h (fun x => F x - h * v x) F := by
  refine ⟨hf, ?_⟩
  rw [hm, exponentialStep]
  congr 1
  funext x
  rw [sub_sub_cancel, mul_comm (2 : ℝ) h, mul_div_mul_left _ _ hh.ne']

variable [TopologicalSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

/-- Uniform upper comparison on the actual central grid. There is no
assumption that the grid values already approximate the given flow. -/
theorem central_grid_le {N : ℕ} {h d T : ℝ} (hh : 0 < h) (hd : 0 ≤ d)
    {s : ℕ → ℝ} (hz : s 0 = 0)
    (hs : ∀ k < N, 0 ≤ s k ∧ s k + h = s (k + 1) ∧ s (k + 1) < T)
    {P : ℕ → Set (X → ℝ)} {m : ℕ → (X → ℝ) → Measure X}
    (hm : ∀ k < N, IsLocalFixedMass (P k) (m k))
    {F v : ℝ → X → ℝ}
    (hc : ∀ᵐ x ∂μ, ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (F 0 x)))
    (hv : ∀ k < N, ∀ᵐ x ∂μ, HasDerivAt (fun t => F t x) (v (s (k + 1)) x) (s (k + 1)))
    (hf : ∀ k < N, F (s (k + 1)) ∈ P k)
    (hmass : ∀ k < N, m k (F (s (k + 1))) =
      μ.withDensity (fun x => ENNReal.ofReal (Real.exp (v (s (k + 1)) x / 2))))
    {u : ℕ → X → ℝ} (hu : u 0 = F 0) (ha : ∀ k < N, Measurable (u k))
    (step : ∀ k < N, SolvesExponentialStep (P k) (m k) μ h (u k) (u (k + 1))) :
    ∀ k ≤ N, ∀ x, u k x ≤ F (s k) x + centralCost d h (s k) := by
  intro k
  induction k with
  | zero =>
    intro _ x
    simp [hu, hz, centralCost]
  | succ k ih =>
    intro hk
    have hk' : k < N := hk
    obtain ⟨hs₀, he, hsT⟩ := hs k hk'
    have flow := central_old_input hh (hf k hk') (hmass k hk')
    have bound := flow.add_const (hm k hk') (centralCost d h (s (k + 1)))
    apply (step k hk').mono bound (hm k hk') hh (ha k hk')
    filter_upwards [hc, ht, hv k hk'] with x hcx htx hvx
    exact (ih hk'.le x).trans (central_shifted_input hd hs₀ hh he hsT hcx htx hvx)

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] in
/-- At a fixed positive final time the bound tends to zero with the step size. -/
theorem central_cost_tendsto (d t : ℝ) :
    Tendsto (fun h => centralCost d h t) (𝓝[>] 0) (𝓝 0) := by
  have hs := scalarShift_tendsto (-d) (d * (1 + Real.log t))
  by_cases h : t = 0
  · simp [h, centralCost]
  refine hs.congr' (Eventually.of_forall fun h' => ?_)
  change scalarShift (-d) (d * (1 + Real.log t)) h' = centralCost d h' t
  rw [centralCost, ite_eq_right h, scalarShift]
  ring

end MMPCheck

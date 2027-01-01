/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Smooth convergence and composition after a local finite prefix -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.CheegerGromovCompactness
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Discarding any fixed finite prefix preserves exactly compact smooth
convergence of the original sequence. -/
theorem mapCInfConvergenceOnCompacts_shift_iff
    (U : Set E) (f : ℕ → E → F) (g : E → F) (N : ℕ) :
    MapCInfConvergenceOnCompacts U (fun n => f (n + N)) g ↔
      MapCInfConvergenceOnCompacts U f g := by
  constructor
  · intro h K hK hKU p ε hε
    obtain ⟨L, hL⟩ := h K hK hKU p ε hε
    refine ⟨L + N, ?_⟩
    intro n hn r hr x hx
    have hN : N ≤ n := by omega
    have htail := hL (n - N) (by omega) r hr x hx
    simpa only [Nat.sub_add_cancel hN] using htail
  · intro h
    exact h.comp_tendsto_atTop (tendsto_add_atTop_nat N)

/-- A fixed smooth coordinate change preserves compact smooth convergence
when the original functions are smooth only after a local finite prefix. -/
theorem mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth [ProperSpace F]
    {D : Set E} {U : Set F} (hD : IsOpen D) (hU : IsOpen U)
    (f : ℕ → F → G) (g : F → G) (σ : E → F)
    (hconv : MapCInfConvergenceOnCompacts U f g)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) U)
    (hg : ContDiffOn ℝ ∞ g U) (hσ : ContDiffOn ℝ ∞ σ D) (hmap : MapsTo σ D U) :
    MapCInfConvergenceOnCompacts D (fun n x => f n (σ x)) (fun x => g (σ x)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  have htail := (mapCInfConvergenceOnCompacts_shift_iff U f g N).mpr hconv
  have hcomp := htail.precomp hD hU hσ hmap
    (fun n => hN (n + N) (by omega)) hg
  exact (mapCInfConvergenceOnCompacts_shift_iff D
    (fun n x => f n (σ x)) (fun x => g (σ x)) N).mp hcomp

end RicciFlow.Analysis.Calculus.Compactness

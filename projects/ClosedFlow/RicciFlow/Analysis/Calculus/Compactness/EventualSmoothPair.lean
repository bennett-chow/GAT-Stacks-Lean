/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition

/-! # Pairing compact smooth limits after finite smoothness prefixes -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.CheegerGromovCompactness
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Two compact smooth limits can be paired along the same original sequence
when their input smoothness holds only eventually. -/
theorem mapCInfConvergenceOnCompacts_prodMk_of_eventually_smooth
    {U : Set E} (hU : IsOpen U) (f : ℕ → E → F) (g : E → F)
    (v : ℕ → E → G) (w : E → G)
    (hfg : MapCInfConvergenceOnCompacts U f g)
    (hvw : MapCInfConvergenceOnCompacts U v w)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) U) (hg : ContDiffOn ℝ ∞ g U)
    (hv : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (v n) U) (hw : ContDiffOn ℝ ∞ w U) :
    MapCInfConvergenceOnCompacts U (fun n x => (f n x, v n x)) (fun x => (g x, w x)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.and hv)
  have hpair := mapCInfConvergence_prodMk hU
    ((mapCInfConvergenceOnCompacts_shift_iff U f g N).mpr hfg)
    ((mapCInfConvergenceOnCompacts_shift_iff U v w N).mpr hvw)
    (fun n => (hN (n + N) (by omega)).1) hg
    (fun n => (hN (n + N) (by omega)).2) hw
  exact (mapCInfConvergenceOnCompacts_shift_iff U
    (fun n x => (f n x, v n x)) (fun x => (g x, w x)) N).mp hpair

end RicciFlow.Analysis.Calculus.Compactness

/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition
import Mathlib.Topology.Compactness.LocallyCompact

/-! # Smooth postcomposition using only the limit's image condition -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.CheegerGromovCompactness
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A fixed smooth outer map preserves compact smooth convergence if the limit
maps into its open smoothness domain. The input sequence need not map into that
domain globally: its required image condition follows eventually on each compact
neighborhood. Input smoothness is also allowed to start after a finite prefix. -/
theorem mapCInfConvergenceOnCompacts_postcomp_of_limit_mapsTo
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (f : ℕ → E → F) (g : E → F) (A : F → G)
    (hconv : MapCInfConvergenceOnCompacts U f g)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) U)
    (hg : ContDiffOn ℝ ∞ g U) (hA : ContDiffOn ℝ ∞ A V)
    (hmap : MapsTo g U V) :
    MapCInfConvergenceOnCompacts U (fun n x => A (f n x)) (fun x => A (g x)) := by
  intro K hK hKU p
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  have hmaps := hconv.eventually_mapsTo hL hLU (hg.continuousOn.mono hLU) hV
    (hmap.mono_left hLU)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.and hmaps)
  have hsub : interior L ⊆ U := interior_subset.trans hLU
  have hlocal : MapCInfConvergenceOnCompacts (interior L) f g :=
    fun C hC hCL => hconv C hC (hCL.trans hsub)
  have htail := (mapCInfConvergenceOnCompacts_shift_iff (interior L) f g N).mpr hlocal
  have hcomp := htail.comp isOpen_interior hV (mapCInfConvergence_const A)
    (fun n => (hN (n + N) (by omega)).1.mono hsub) (hg.mono hsub)
    (fun _ => hA) hA (hmap.mono_left hsub)
    (fun n => ((hN (n + N) (by omega)).2).mono_left interior_subset)
  have horiginal := (mapCInfConvergenceOnCompacts_shift_iff (interior L)
    (fun n x => A (f n x)) (fun x => A (g x)) N).mp hcomp
  exact horiginal K hK hKL p

end RicciFlow.Analysis.Calculus.Compactness

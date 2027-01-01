/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.TwoDimensionalMorrey
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

/-! # Local smooth chart functions need no supplied global extension

A cutoff PRODUCES a smooth extension around the closed physical chart ball.
Its values and derivatives agree with the original function there. Therefore
the gradient seminorm in the oscillation estimate uses only the ORIGINAL
local function on the physical ball.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Sobolev

/-- Physical-scale Morrey for a function smooth only on a larger local chart.
The extension and its derivative identities are derived, not additional inputs. -/
theorem local_two_dimensional_oscillation_le_fourth_gradient_norm
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (c : EuclideanSpace ℝ (Fin 2))
    {h : ℝ} (hh : 0 < h) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (ball c (2 * h)))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball c h) (hy : y ∈ ball c h) :
    |u x - u y| ≤ twoDimensionalFourthMorreyConstant * h ^ (1 / 2 : ℝ) *
      (eLpNorm (fun z => ‖fderiv ℝ u z‖) 4 (volume.restrict (ball c h))).toReal := by
  have hKU : closedBall c h ⊆ ball c (2 * h) := by
    intro z hz
    exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith))
  obtain ⟨v, hv, _, heq⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact
      (isCompact_closedBall c h) isOpen_ball hKU hu
  have hlocal (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ ball c h) : v =ᶠ[𝓝 z] u :=
    heq.filter_mono (nhds_le_nhdsSet (ball_subset_closedBall hz))
  have hderiv : (fun z => ‖fderiv ℝ v z‖) =ᵐ[volume.restrict (ball c h)]
      (fun z => ‖fderiv ℝ u z‖) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    rw [(hlocal z hz).fderiv_eq]
  have hb := two_dimensional_oscillation_le_fourth_gradient_norm hv c hh hx hy
  rw [(hlocal x hx).eq_of_nhds, (hlocal y hy).eq_of_nhds, eLpNorm_congr_ae hderiv] at hb
  exact hb

end RicciFlow.Analysis.Sobolev

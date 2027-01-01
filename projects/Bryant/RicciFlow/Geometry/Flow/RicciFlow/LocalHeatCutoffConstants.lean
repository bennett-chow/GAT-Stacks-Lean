/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.CutoffIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Universal constants for local heat cutoffs

Every constant is an explicit function of dimension, alpha and K only.
The physical-scale identity retains every positive spatial radius.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter DifferentialGeometry
open scoped Topology ContDiff

namespace DifferentialGeometry.PDE.RicciFlow
/-- The dimensionless inner plateau radius, determined only by the local geometry parameters. -/
def localHeatCutoffScale (α K : ℝ) : ℝ := α * Real.exp (-K) / 8
/-- The dimensionless decay constant obtained from the exact scalar quartic operator bound. -/
def localHeatCutoffDecay (n : ℕ) (α K : ℝ) : ℝ :=
  (4*(n-1 : ℝ)*Analysis.CutoffProfile.derivBound^2 +
    K*(localHeatCutoffScale α K)^2/2+3)^2 / (2*(localHeatCutoffScale α K)^2)
/-- The moving outer support radius, in units of the physical radius. -/
def localHeatCutoffOuterRadius (α K : ℝ) : ℝ := 4*localHeatCutoffScale α K
/-- A positive radius and value bound shared by the inner core, uniform in the flow and scale. -/
def localHeatCutoffCoreRadius (n : ℕ) (α K : ℝ) : ℝ :=
  min (localHeatCutoffScale α K/2) (Real.exp (-localHeatCutoffDecay n α K)/2)
theorem localHeatCutoffScale_pos {α K : ℝ} (hα : 0 < α) :
    0 < localHeatCutoffScale α K := by
  unfold localHeatCutoffScale
  positivity
theorem localHeatCutoffDecay_nonneg (n : ℕ) (α K : ℝ) :
    0 ≤ localHeatCutoffDecay n α K := by
  unfold localHeatCutoffDecay
  positivity
theorem localHeatCutoffCoreRadius_pos (n : ℕ) {α K : ℝ} (hα : 0 < α) :
    0 < localHeatCutoffCoreRadius n α K := by
  have hA := localHeatCutoffScale_pos (K := K) hα
  unfold localHeatCutoffCoreRadius
  positivity
theorem localHeatCutoffCoreRadius_le_outer (n : ℕ) {α K : ℝ} (hα : 0 < α) :
    localHeatCutoffCoreRadius n α K ≤ localHeatCutoffOuterRadius α K := by
  have hA := localHeatCutoffScale_pos (K := K) hα
  unfold localHeatCutoffCoreRadius localHeatCutoffOuterRadius
  exact (min_le_left _ _).trans (by linarith)
theorem localHeatCutoff_physicalDecay (n : ℕ) {α K r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    let A := localHeatCutoffScale α K
    let B := 2*(n-1 : ℝ)*Analysis.CutoffProfile.derivBound^2/(A*r/2)+(K/r^2)*(A*r/2)
    (B*(A*r)+3)^2/(2*(A*r)^2) = localHeatCutoffDecay n α K/r^2 := by
  have hA := (localHeatCutoffScale_pos (K := K) hα).ne'
  dsimp only [localHeatCutoffDecay]
  field_simp
  ring
end DifferentialGeometry.PDE.RicciFlow

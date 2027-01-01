/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLimitLine
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Strong defects adapted to the actual increasing closed source slabs

Bamler III, arXiv:2009.03243v2, `Thm_limit_from_strong_splitting`,
requires strong splitting on increasingly long genuine source intervals.
Increasing each defect to at least `1/(n+1)` preserves the same splitting
maps and makes their full splitting windows lie in the actual nth slab.
This supplies time compatibility only, not global limit splitting.
-/
noncomputable section
open Set Filter DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- An arbitrarily small defect is enlarged only enough to fit its actual source slab. -/
def closedStrongLineAdmissibleDefect (ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  max (ε n) ((n:ℝ)+1)⁻¹

theorem closedStrongLineAdmissibleDefect_pos (ε : ℕ → ℝ) (n : ℕ) :
    0 < closedStrongLineAdmissibleDefect ε n :=
  lt_of_lt_of_le (inv_pos.mpr (by positivity)) (le_max_right _ _)

theorem closedStrongLineAdmissibleDefect_tendsto {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (closedStrongLineAdmissibleDefect ε) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  change Tendsto (fun n => max (ε n) ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa only [max_self] using hε.max hh

/-- Both endpoints, hence the whole splitting band, are genuine source times.
No comparison between the original defect and the slab length is assumed. -/
theorem closedStrongLineAdmissibleDefect_window {h : ℝ} (hh : 0 ≤ h)
    (ε : ℕ → ℝ) (n : ℕ) :
    Icc (splittingStart h (closedStrongLineAdmissibleDefect ε n) 1)
      (splittingEnd h (closedStrongLineAdmissibleDefect ε n) 1) ⊆
        (closedPoleSlab n h hh).carrier := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hi : (closedStrongLineAdmissibleDefect ε n)⁻¹ ≤ (n:ℝ)+1 := by
    calc
      _ ≤ (((n:ℝ)+1)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hn) (le_max_right _ _)
      _ = _ := inv_inv _
  have hp := closedStrongLineAdmissibleDefect_pos ε n
  intro s hs
  change -((n:ℝ)+1) ≤ s ∧ s ≤ h
  simp only [splittingStart,splittingEnd,one_pow,mul_one] at hs
  constructor <;> linarith only [hs.1,hs.2,hh,hi,hp]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The actual strong-splitting hypotheses retain all their quantifiers and
kernels after admissible defect enlargement. No new geometric input occurs. -/
theorem closedStrongLine_eventually_admissible
    {h : ℝ} (hh : 0 ≤ h)
    (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {ε : ℕ → ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < ε n)
    (hstrong : ∀ᶠ n in atTop,
      IsStronglySplit (g n)
        (heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth)
        h (ε n) 1 (p n) 1) :
    ∀ᶠ n in atTop, IsStronglySplit (g n)
      (heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth)
      h (closedStrongLineAdmissibleDefect ε n) 1 (p n) 1 := by
  filter_upwards [hpos,hstrong] with n hn hs
  exact hs.mono hn (le_max_left _ _)

end RicciFlow.VolumeDichotomy

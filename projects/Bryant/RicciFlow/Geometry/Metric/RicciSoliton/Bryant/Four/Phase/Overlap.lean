/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Phase.Invariance
import DifferentialGeometry.Analysis.ODE.Uniqueness

/-! # Continuation of the cap in the original distance coordinate

The physical vector field is autonomous. Translating its forward orbit to
the chosen positive radius preserves its equation, and ODE uniqueness
identifies the entire overlap with the given cap.
-/

noncomputable section
open Set
open scoped ContDiff
namespace BryantFour.Phase

/-- A local solution with an admissible interior value extends in radial
distance, agreeing throughout the positive overlap. -/
theorem exists_extension {H a e : ℝ} (hH : 0 < H) (ha : a ∈ Ioo 0 e)
    (q : ℝ → ℝ × ℝ) (hq : ∀ r ∈ Ioo 0 e, HasDerivAt q (field H (q r)) r)
    (hp : 0 < (q a).1) (hpl : (q a).1 < 1) (hw : 0 < (q a).2)
    (hP : (field H (q a)).1 < 0) :
    ∃ u : ℝ → ℝ × ℝ, ContDiff ℝ ∞ u ∧ EqOn u q (Ioo a e) ∧
      ∀ r ∈ Ioi a, HasDerivAt u (field H (u r)) r ∧
        0 < (u r).1 ∧ (u r).1 ≤ 1 ∧ 0 < (u r).2 ∧ (field H (u r)).1 < 0 := by
  obtain ⟨γ, hγ0, hγsmooth, hγ⟩ := exists_forward_curve hH hp hpl hw hP
  let u := fun r : ℝ => γ (r - a)
  have hu (r : ℝ) (hr : a ≤ r) : HasDerivAt u (field H (u r)) r := by
    have h := ((hγ (r - a) (sub_nonneg.mpr hr)).1).scomp r ((hasDerivAt_id r).sub_const a)
    simpa [u, Function.comp_def] using h
  have hext : IsIntegralCurveOn u (fun _ => field H) (Ico a e) :=
    fun r hr => (hu r hr.1).hasDerivWithinAt
  have hloc : IsIntegralCurveOn q (fun _ => field H) (Ico a e) :=
    fun r hr => (hq r ⟨ha.1.trans_le hr.1, hr.2⟩).hasDerivWithinAt
  have hmatch := DifferentialGeometry.Analysis.ODE.IsIntegralCurveOn.eqOn_of_contDiffOn
    hext hloc ordConnected_Ico ((contDiff_field hH 1).comp contDiff_snd).contDiffOn
    (show a ∈ Ico a e from ⟨le_rfl, ha.2⟩) (show u a = q a by simpa [u] using hγ0)
  refine ⟨u, hγsmooth.comp (contDiff_id.sub contDiff_const), hmatch.mono Ioo_subset_Ico_self, ?_⟩
  intro r hr
  exact ⟨hu r hr.le, (hγ (r - a) (sub_nonneg.mpr hr.le)).2⟩

end BryantFour.Phase

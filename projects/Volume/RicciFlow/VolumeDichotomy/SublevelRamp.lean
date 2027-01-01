/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Left differentiation of a weighted potential sublevel integral

The left derivative of the positive part `max (t - f x) 0` selects the
strict sublevel, including when the level set carries mass.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace RicciFlow.VolumeDichotomy

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f w : X → ℝ}

omit [TopologicalSpace X] [BorelSpace X] [T2Space X] [IsFiniteMeasureOnCompacts μ] in
private theorem ramp_restrict_eq {s t : ℝ} (hst : s ≤ t) :
    (∫ x in {x | f x < t}, max (s - f x) 0 * w x ∂μ) =
      ∫ x, max (s - f x) 0 * w x ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : t ≤ f x := le_of_not_gt hx
  simp [max_eq_right (sub_nonpos.mpr (hst.trans h))]

/-- Proper sublevels localize the integral. On a fixed larger sublevel the
ramps have one integrable majorant for all nearby parameters. -/
theorem continuous_integral_sublevelRamp (hf : Continuous f) (hw : Continuous w)
    (hK : ∀ t : ℝ, IsCompact {x | f x ≤ t}) :
    Continuous (fun t => ∫ x, max (t - f x) 0 * w x ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro t
  let b := t + 1
  let U := {x | f x < b}
  have hsub : U ⊆ {x | f x ≤ b} := by
    intro x hx
    exact (show f x < b from hx).le
  have hnear : ∀ᶠ s in 𝓝 t, s < b := gt_mem_nhds (by dsimp [b]; linarith)
  let F := fun s (x : X) => max (s - f x) 0 * w x
  have hc (s : ℝ) : Continuous (F s) :=
    ((continuous_const.sub hf).max continuous_const).mul hw
  have hlim : ContinuousAt (fun s => ∫ x in U, F s x ∂μ) t := by
    apply continuousAt_of_dominated (bound := fun x => |F b x|)
    · exact Eventually.of_forall fun s => (hc s).aestronglyMeasurable
    · filter_upwards [hnear] with s hs
      exact Eventually.of_forall fun x => by
        simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ (0 : ℝ))]
        exact mul_le_mul_of_nonneg_right
          (max_le_max_right 0 (sub_le_sub_right hs.le _)) (abs_nonneg _)
    · exact ((hc b).abs.continuousOn.integrableOn_compact (hK b)).mono_set hsub
    · exact Eventually.of_forall fun x =>
        (((continuous_id.sub continuous_const).max continuous_const).mul
          continuous_const).continuousAt
  apply hlim.congr_of_eventuallyEq
  filter_upwards [hnear] with s hs
  exact (ramp_restrict_eq (μ := μ) (f := f) (w := w) hs.le).symm

/-- Differentiate on the fixed open set `{f < t}`, then restrict the parameter
to the left of `t`. Points with `f x = t` have zero contribution there. -/
theorem hasDerivWithinAt_integral_sublevelRamp (hf : Continuous f) (hw : Continuous w)
    (t : ℝ) (hK : IsCompact {x | f x ≤ t}) :
    HasDerivWithinAt (fun s => ∫ x, max (s - f x) 0 * w x ∂μ)
      (∫ x in {x | f x < t}, w x ∂μ) (Iic t) t := by
  let U := {x | f x < t}
  have hsub : U ⊆ {x | f x ≤ t} := by
    intro x hx
    exact (show f x < t from hx).le
  have hU : MeasurableSet U := (isOpen_lt hf continuous_const).measurableSet
  let F := fun s (x : X) => max (s - f x) 0 * w x
  have hc (s : ℝ) : Continuous (F s) :=
    ((continuous_const.sub hf).max continuous_const).mul hw
  have hd := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ.restrict U)
    (F := F) (F' := w) (bound := w) (s := univ) (x₀ := t) univ_mem
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    (((hc t).continuousOn.integrableOn_compact hK).mono_set hsub)
    hw.aestronglyMeasurable (by
      refine Eventually.of_forall fun x => LipschitzWith.lipschitzOnWith ?_
      apply LipschitzWith.of_dist_le_mul
      intro s r
      simp only [F, Real.dist_eq, Real.coe_nnabs, ← sub_mul, abs_mul]
      rw [mul_comm |w x|]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (s - f x) (r - f x) 0)
    ((hw.continuousOn.integrableOn_compact hK).mono_set hsub) (by
      filter_upwards [ae_restrict_mem hU] with x hx
      have hxt : f x < t := hx
      have hlin := ((hasDerivAt_id t).sub_const (f x)).mul_const (w x)
      have hlin' : HasDerivAt (fun s => (s - f x) * w x) (w x) t := by simpa using hlin
      apply hlin'.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hxt] with s hs
      simp [F, max_eq_left (sub_nonneg.mpr hs.le)])
  exact hd.2.hasDerivWithinAt.congr_of_mem (fun s hs => (ramp_restrict_eq hs).symm) self_mem_Iic

end RicciFlow.VolumeDichotomy

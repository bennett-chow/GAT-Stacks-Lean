/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAnalyticDet
import OriginalDiscDensityFrameSources

/-! # Logarithmic height and smooth metric weight -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The exceptional factor is represented by a local
holomorphic equation A. All metric weights are included
in the smooth real function L, including across the zeros.
The logarithm is only taken on the positive set. -/
def nativeDiscLogHeightContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (K U : Set E) (q u L : E → ℝ) (s A : E → ℂ) (b : E → E),
    nativeDiscPatch K U q u s b → ContDiffOn ℝ 2 L U → AnalyticOnNhd ℂ A U →
    (∀ p ∈ U, u p = Real.exp (L p) * ‖A p‖ ^ 2) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, 0 < q x →
      ContDiffAt ℝ 2 (Real.log ∘ q) x ∧
      ∀ v, nativeDiscLevi (Real.log ∘ q) x v = nativeDiscLevi L x v ∧
        |nativeDiscLevi (Real.log ∘ q) x v| ≤ C * ‖v‖ ^ 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem compact_levi {K U : Set E} {L : E → ℝ}
    (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) (hl : ContDiffOn ℝ 2 L U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v, |nativeDiscLevi L x v| ≤ C * ‖v‖ ^ 2 := by
  let H := fderiv ℝ (fderiv ℝ L)
  have hc : ContinuousOn H U :=
    (hl.fderiv_of_isOpen (m := 1) ho (by decide)).continuousOn_fderiv_of_isOpen ho le_rfl
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hc.mono hs)
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro x hx v
  have hb (w : E) : |H x w w| ≤ max 0 C * ‖w‖ ^ 2 := by
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact (H x).le_of_opNorm₂_le_of_le ((hC x hx).trans (le_max_right _ _)) le_rfl le_rfl
  have hi := hb (Complex.I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at hi
  change |(H x v v + H x (Complex.I • v) (Complex.I • v)) / 2| ≤ _
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ zero_lt_two).mpr ((abs_add_le _ _).trans (by linarith only [hb v, hi]))

private theorem remove_section (q L : E → ℝ) (J : E → ℂ) (x : E)
    (hl : ContDiffAt ℝ 2 L x) (hj : AnalyticAt ℂ J x) (hp : 0 < q x)
    (he : ∀ᶠ y in 𝓝 x, q y = Real.exp (L y) * ‖J y‖ ^ 2) :
    ContDiffAt ℝ 2 (Real.log ∘ q) x ∧
    nativeDiscLevi (Real.log ∘ q) x = nativeDiscLevi L x := by
  have hn : J x ≠ 0 := by
    intro h
    apply hp.ne'
    simpa [h] using he.self_of_nhds
  let u := fun y => L y + 2 * Real.log ‖J y‖ + 0
  have hu : Real.log ∘ q =ᶠ[𝓝 x] u := by
    filter_upwards [he, hj.continuousAt.eventually_ne hn] with y hy hn'
    change Real.log (q y) = L y + 2 * Real.log ‖J y‖ + 0
    rw [hy, Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn')),
      Real.log_exp, Real.log_pow, Nat.cast_ofNat, add_zero]
  obtain ⟨h₁, h₂⟩ := native_disc_correction id L J x 2 0 contDiffAt_id hl hj hn
  refine ⟨h₁.congr_of_eventuallyEq hu, ?_⟩
  funext v
  have hv : nativeDiscLevi u x v = nativeDiscLevi L x v := by
    simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using h₂ v
  rw [← hv]
  unfold nativeDiscLevi
  rw [(hu.fderiv (𝕜 := ℝ)).fderiv_eq]

/-- Bound the smooth weight before deleting any zeros.
The composite section is nonzero wherever the height is positive. -/
theorem native_disc_log_height : nativeDiscLogHeightContract := by
  intro E _ _ _ K U q u L s A b h hl ha hu
  let W := nativeDiscNumerator s b
  let J := fun y => A y * s y * (W y).det
  have hw : AnalyticOnNhd ℂ W U := (native_disc_compact K U q u s b h).1
  obtain ⟨hk, ho, hs, _, _, hS, _, he⟩ := h
  obtain ⟨C, hc, hC⟩ := compact_levi hk ho hs hl
  refine ⟨C, hc, ?_⟩
  intro x hx hp
  have h₀ := hs hx
  have hj : AnalyticAt ℂ J x :=
    ((ha x h₀).mul (hS x h₀)).mul (native_disc_analytic_det W x (hw x h₀))
  have hn : ∀ᶠ y in 𝓝 x, q y = Real.exp (L y) * ‖J y‖ ^ 2 := by
    filter_upwards [ho.mem_nhds h₀] with y hy
    rw [he y hy, hu y hy]
    unfold J W
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    ring
  obtain ⟨hreg, hlevi⟩ := remove_section q L J x (hl.contDiffAt (ho.mem_nhds h₀)) hj hp hn
  exact ⟨hreg, fun v => ⟨congrFun hlevi v, by rw [hlevi]; exact hC x hx v⟩⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_log_height))

end DifferentialGeometry.PDE.RicciFlow
end

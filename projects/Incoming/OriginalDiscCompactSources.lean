/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCompact
import OriginalDiscQuotientSources

/-! # Positive-height balls in compact projection charts -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- A smaller radius and larger bound can be used after
a finite cover is chosen. Positivity is needed only at x.
The equation for the projection is tested on the positive locus. -/
def nativeDiscPatchBoundsContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (K U : Set E) (q u : E → ℝ) (s : E → ℂ) (b : E → E),
    nativeDiscPatch K U q u s b →
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ a H : ℝ, 0 < a → a ≤ A → C ≤ H →
    ∀ x ∈ K, q x ∈ Ioc (0 : ℝ) 1 →
      (∀ z ∈ ball x (a * q x), z ∈ U ∧ q x / 2 ≤ q z) ∧
      ∀ f : E → E, (∀ z ∈ U, 0 < q z → s z • f z = b z) →
        nativeDiscSectionData s b f x a H (q x)

/-- Apply the mean value bound to the real height on the original
ball. Restrict the section equation only after proving positivity. -/
theorem native_disc_patch_bounds : nativeDiscPatchBoundsContract := by
  intro E _ _ _ K U q u s b h
  obtain ⟨r, C, hr, hc, hbound⟩ := (native_disc_compact K U q u s b h).2
  obtain ⟨_, ho, _, hq, _, hs, hb, _⟩ := h
  refine ⟨min r (1 / (2 * C)), 2 * C, by positivity, by positivity, ?_⟩
  intro a H ha hA hH x hx hQ
  have hCH : C ≤ H := by linarith only [hc, hH]
  have hp := hQ.1
  have hr' := mul_pos ha hp
  have hsub : ball x (a * q x) ⊆ ball x r :=
    ball_subset_ball ((mul_le_of_le_one_right ha.le hQ.2).trans (le_min_iff.mp hA).1)
  have hu (z : E) (hz : z ∈ ball x r) : z ∈ U := (hbound x hx z hz).1
  have hd (z : E) (hz : z ∈ ball x r) : DifferentiableAt ℝ q z :=
    (hq.contDiffAt (ho.mem_nhds (hu z hz))).differentiableAt one_ne_zero
  have hhalf (z : E) (hz : z ∈ ball x (a * q x)) : z ∈ U ∧ q x / 2 ≤ q z := by
    have ht := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le hd
      (fun w hw => (hbound x hx w hw).2.1) (mem_ball_self hr) (hsub hz)
    have hz' : ‖z - x‖ < a * q x := by rwa [← dist_eq_norm]
    have ha' := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp (le_min_iff.mp hA).2
    have hle : ‖q z - q x‖ ≤ q x / 2 := calc
      _ ≤ C * (a * q x) := ht.trans (mul_le_mul_of_nonneg_left hz'.le hc.le)
      _ = a * (2 * C) * (q x / 2) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ha'
    rw [Real.norm_eq_abs] at hle
    exact ⟨hu z (hsub hz), by linarith only [(abs_le.mp hle).1]⟩
  refine ⟨hhalf, ?_⟩
  intro f hf
  refine ⟨fun z hz => hs z (hhalf z hz).1, fun z hz => hb z (hhalf z hz).1,
    fun z hz => hf z (hhalf z hz).1 ((half_pos hp).trans_le (hhalf z hz).2), ?_, ?_⟩
  · have hm := (hbound x hx x (hsub (mem_ball_self hr'))).2.2.2.1
    exact hm.trans (mul_le_mul_of_nonneg_right hCH (sq_nonneg _))
  · intro z hz
    obtain ⟨_, _, hl, _, h₁, h₂, h₃, h₄⟩ := hbound x hx z (hsub hz)
    refine ⟨?_, h₁.trans hCH, h₂.trans hCH, h₃.trans hCH, h₄.trans hCH⟩
    have ht := mul_le_mul_of_nonneg_right hH (sq_nonneg ‖s z‖)
    linarith only [ht, hl, (hhalf z hz).2]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_patch_bounds))

end DifferentialGeometry.PDE.RicciFlow
end

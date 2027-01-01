/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffTrace
import OriginalLocalTraceSources

/-! # The interior estimate with a smooth cutoff -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Apply a cutoff supported on the patch. The solution is
assumed smooth only on that patch and need not have compact support. -/
def nativeCutoffSchauderContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B A K : ℝ), 1 ≤ B → 1 ≤ A → 1 ≤ K →
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (r : ℝ) (V W O : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
      (Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ),
      nativeFrameCover V G → nativePatchTraceBounds V G Q B → nativePatchControl V Q A r →
      IsOpen W → W.Nonempty → W ⊆ V → IsOpen O → O ⊆ W →
      (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ min r 1) →
      ∀ (χ : E → ℝ), HasCompactSupport χ → tsupport χ ⊆ W →
        EqOn χ (fun _ => 1) O → nativeJetBound W K 2 χ →
        ∀ (u : E → ℝ) (C : ℝ), 0 ≤ C → nativeJetBound W C 1 u →
          nativeHalfBound W C (fun x => Q x (fderiv ℝ (fderiv ℝ u) x)) →
          nativeHessianBound O (D * C) u

private theorem cutoff_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E) (χ u : E → ℝ) (hs : tsupport χ ⊆ W)
    (hχ : ∀ x ∈ W, ContDiffAt ℝ ∞ χ x) (hu : ∀ x ∈ W, ContDiffAt ℝ ∞ u x) :
    ContDiff ℝ ∞ (χ * u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact (hχ x (hs hx)).mul (hu x (hs hx))
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
  rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hy, zero_mul]

private theorem cutoff_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Set E) (χ u : E → ℝ) (ho : IsOpen O) (he : EqOn χ (fun _ => 1) O)
    (L : ℝ) (h : nativeHessianBound univ L (χ * u)) : nativeHessianBound O L u := by
  have he' (x : E) (hx : x ∈ O) : χ * u =ᶠ[𝓝 x] u := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [Pi.mul_apply, he hy, one_mul]
  have hh (x : E) (hx : x ∈ O) :
      fderiv ℝ (fderiv ℝ (χ * u)) x = fderiv ℝ (fderiv ℝ u) x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (he' y hy).fderiv_eq
  constructor
  · intro x hx
    rw [← hh x hx]
    exact h.1 x (mem_univ _)
  intro x hx y hy
  rw [← hh x hx, ← hh y hy]
  exact h.2 x (mem_univ _) y (mem_univ _)

/-- The cutoff product is globally smooth by vanishing off
its support. On the open core its Hessian is the original one. -/
theorem native_cutoff_schauder : nativeCutoffSchauderContract := by
  intro E _ _ B A K hb ha hk
  obtain ⟨D, hd, h⟩ := native_cutoff_trace E B K hb hk
  have hA := zero_le_one.trans ha
  have hB := zero_le_one.trans hb
  have hK := zero_le_one.trans hk
  have hD := zero_le_one.trans hd
  refine ⟨A * (K + D), ha.trans (le_mul_of_one_le_right hA (by linarith)), ?_⟩
  intro r V W O G Q hf hq hp hw hn hs ho _ hdiam χ hχk hχs he hχ u C hc hu hf'
  have h₀ (x : E) (hx : x ∈ W) :
      ∃ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, Q x = nativeFrozenTraceMap d := by
    obtain ⟨d, hd'⟩ := hf x (hs hx)
    exact ⟨d, hq.1 x (hs hx) d hd'⟩
  have ht : nativeHalfBound W B Q := by
    refine ⟨fun x hx => hq.2.1 x (hs hx), ?_⟩
    intro x hx y hy
    have hl := (le_min_iff.mp (hdiam x hx y hy)).2
    have hl' : ‖x - y‖ ≤ Real.sqrt ‖x - y‖ := by
      apply (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mpr
      nlinarith [norm_nonneg (x - y)]
    exact (hq.2.2 x (hs hx) y (hs hy)).trans (mul_le_mul_of_nonneg_left hl' hB)
  have ht' := h W Q h₀ ht χ u C hc hχ hu hf'
  have hL := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK : D ≤ K + D) hc
  apply cutoff_hessian O χ u ho he
  rw [mul_assoc]
  refine hp W hw hn hs (fun x hx y hy => (le_min_iff.mp (hdiam x hx y hy)).1)
    (χ * u) _ (cutoff_smooth W χ u hχs hχ.1.1.1 hu.1.1) hχk.mul_right
    (tsupport_mul_subset_left.trans hχs) (by positivity) ?_ ?_ ?_
  · intro x hx
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul ((hχ.1.1.2.1 x hx).trans (le_add_of_nonneg_right hD))
      (hu.1.2.1 x hx) (abs_nonneg _) (by positivity)
  · exact fun x hx => (ht'.1 x hx).trans hL
  exact fun x hx y hy => (ht'.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_cutoff_schauder))

end DifferentialGeometry.PDE.RicciFlow
end

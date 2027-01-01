/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalTrace
import OriginalTraceVariationSources

/-! # Schauder on open patches in the metric chart -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Select a single trace field on the convex region and obtain
the compact estimate using source bounds only on each patch. -/
def nativeLocalSchauderContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (R : ℝ), 1 ≤ R →
    ∃ B A r : ℝ, 1 ≤ B ∧ 1 ≤ A ∧ 0 < r ∧
    ∀ (U V : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
      nativeFrameCover U G → V ⊆ U → Convex ℝ V →
      (∀ z ∈ V, (∀ a, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) ∧
        ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
          |fderiv ℝ (fun q => G q a d) z v| ≤ R) →
      ∃ Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ,
        nativePatchTraceBounds V G Q B ∧ nativePatchControl V Q A r

private theorem patch_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W K : Set E) (ho : IsOpen W) (hk : IsClosed K) (hs : K ⊆ W) (C : ℝ)
    (f : E → ℝ) (hc : 0 ≤ C) (hz : ∀ x ∉ K, f x = 0)
    (hh : ∀ x ∈ W, ∀ y ∈ W, |f x - f y| ≤ C * Real.sqrt ‖x - y‖) :
    ∀ x y, |f x - f y| ≤ C * Real.sqrt ‖x - y‖ := by
  have hm (x : E) (hx : x ∈ W) (y : E) (hy : y ∉ W) :
      |f x - f y| ≤ C * Real.sqrt ‖x - y‖ := by
    have hy' : y ∉ K := fun h => hy (hs h)
    have sub : segment ℝ x y ⊆ W ∪ Kᶜ :=
      fun z _ => or_iff_not_imp_left.mpr fun h hz' => h (hs hz')
    obtain ⟨z, hseg, hw, hK⟩ := (convex_segment x y).isPreconnected W Kᶜ ho
      hk.isOpen_compl sub ⟨x, left_mem_segment ℝ x y, hx⟩ ⟨y, right_mem_segment ℝ x y, hy'⟩
    have hd := Metric.mem_closedBall.mp (segment_subset_closedBall_left x y hseg)
    rw [dist_comm z x, dist_eq_norm, dist_eq_norm] at hd
    rw [hz y hy', ← hz z hK]
    exact (hh x hx z hw).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) hc)
  intro x y
  by_cases hx : x ∈ W
  · by_cases hy : y ∈ W
    · exact hh x hx y hy
    exact hm x hx y hy
  by_cases hy : y ∈ W
  · rw [abs_sub_comm, norm_sub_rev]
    exact hm y hy x hx
  rw [hz x (fun h => hx (hs h)), hz y (fun h => hy (hs h)), sub_self, abs_zero]
  positivity

/-- Globalize the data of the compact test without changing
their constant. No boundary regularity of the patch is required. -/
theorem native_local_schauder : nativeLocalSchauderContract := by
  intro E _ _ _ _ R hr
  obtain ⟨B, hb, h⟩ := native_local_trace E R hr
  obtain ⟨A, r, ha, hr', hm⟩ := native_metric_schauder E R hr
  refine ⟨B, A, r, hb, ha, hr', ?_⟩
  intro U V G hg hf hs hv hG
  obtain ⟨hl, d, hd, hq⟩ := h U V G hg hf hs hv hG
  let Q := fun x => nativeFrozenTraceMap (d x)
  refine ⟨Q, hq, ?_⟩
  intro W ho hn hw hdiam u C hu hk huW hc hb' f h₀ h₁
  have hz (x : E) (hx : x ∉ tsupport u) : f x = 0 := by
    have ht : fderiv ℝ (fderiv ℝ u) x = 0 :=
      fderiv_of_notMem_tsupport ℝ fun h' => hx (tsupport_fderiv_subset ℝ h')
    exact (congrArg (Q x) ht).trans (map_zero _)
  have ht (x : E) : nativeMetricTrace (d x) x u = f x := by
    simp [f, Q, nativeFrozenTraceMap, nativeMetricTrace]
  refine hm W G d hn hdiam (fun x hx => hd x (hw hx)) (fun x hx => (hG x (hw hx)).1)
    (fun x hx => hg.1.2.2.1 x (hs (hw hx)))
    (fun x hx y hy => hl x (hw hx) y (hw hy)) u C hu hk huW hc ?_ ?_ ?_
  · intro x
    by_cases hx : x ∈ tsupport u
    · exact hb' x (huW hx)
    rwa [image_eq_zero_of_notMem_tsupport hx, abs_zero]
  · simp only [ht]
    intro x
    by_cases hx : x ∈ tsupport u
    · exact h₀ x (huW hx)
    rwa [hz x hx, abs_zero]
  simp only [ht]
  exact patch_extension W (tsupport u) ho (isClosed_tsupport _) huW C f hc hz h₁

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_local_schauder))

end DifferentialGeometry.PDE.RicciFlow
end

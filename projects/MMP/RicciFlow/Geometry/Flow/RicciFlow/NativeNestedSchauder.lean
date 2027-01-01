/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeMeanAbsorption

/-! # Interior estimates on nested balls -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Iterate the one-derivative estimate on strict intermediate
balls. Only the second jet of the scalar occurs in the input. -/
def nativeNestedSchauderContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E],
    (∀ (V O : Set E),
      IsOpen V → Convex ℝ V → IsCompact (closure O) → closure O ⊆ V →
      ∀ (k : ℕ) (R C : ℝ), 1 ≤ R → 1 ≤ C → ∃ L : ℝ, 1 ≤ L ∧
      ∀ (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
        nativeFrameCover U G → V ⊆ U →
        (∀ z ∈ V, (∀ a, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) ∧
          ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
            |fderiv ℝ (fun q => G q a d) z v| ≤ R) →
        ∀ (Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (u f : E → ℝ),
          (∀ z ∈ V, ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
            Matrix.of (fun i j => G z (d i) (d j)) = 1 → Q z = nativeFrozenTraceMap d) →
          nativeJetBound V C k Q → nativeJetBound V C (k + 1) u → nativeJetBound V C k f →
          (∀ z ∈ V, Q z (fderiv ℝ (fderiv ℝ u) z) = f z) → nativeJetBound O L (k + 2) u) →
    ∀ (a : E) (r s : ℝ), 0 < r → r < s →
    let V := Metric.ball a s
    let O := Metric.ball a r
    ∀ (k : ℕ) (R C : ℝ), 1 ≤ R → 1 ≤ C → ∃ L : ℝ, 1 ≤ L ∧
    ∀ (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
      nativeFrameCover U G → V ⊆ U →
      (∀ z ∈ V, (∀ a, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) ∧
        ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
          |fderiv ℝ (fun q => G q a d) z v| ≤ R) →
      ∀ (Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (u f : E → ℝ),
        (∀ z ∈ V, ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
          Matrix.of (fun i j => G z (d i) (d j)) = 1 → Q z = nativeFrozenTraceMap d) →
        nativeJetBound V C k Q → nativeJetBound V C 2 u → nativeJetBound V C k f →
        (∀ z ∈ V, Q z (fderiv ℝ (fderiv ℝ u) z) = f z) → nativeJetBound O L (k + 2) u

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Recover one derivative at a time. The smaller index runs on
the larger ball, so its output supplies the required input jet. -/
theorem native_nested_schauder : nativeNestedSchauderContract := by
  intro E _ _ _ _ hstep a r s hr hrs
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  dsimp only
  intro k
  induction k generalizing r with
  | zero =>
    intro R C _ hc
    refine ⟨C, hc, ?_⟩
    intro U G _ _ _ _ Q u f _ _ hu _ _
    exact native_jet_restrict (Metric.ball_subset_ball hrs.le) hu
  | succ k ih =>
    intro R C hR hC
    let t := (r + s) / 2
    have hrt : r < t := by unfold t; linarith
    have hts : t < s := by unfold t; linarith
    have hv : Metric.ball a t ⊆ Metric.ball a s := Metric.ball_subset_ball hts.le
    have hk : IsCompact (closure (Metric.ball a r)) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    obtain ⟨B, _, hb⟩ := ih t (hr.trans hrt) hts R C hR hC
    obtain ⟨L, hL, hl⟩ := hstep (Metric.ball a t) (Metric.ball a r) Metric.isOpen_ball
      (convex_ball _ _) hk (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball hrt)) (k + 1) R (max C B) hR
          (hC.trans (le_max_left _ _))
    refine ⟨L, hL, ?_⟩
    intro U G hg hd hs hG Q u f he hq hu hf hp
    have hj := hb U G hg hd hs hG Q u f he hq.1 hu hf.1 hp
    exact hl U G hg hd (hv.trans hs) (fun z hz => hG z (hv hz)) Q u f
      (fun z hz => he z (hv hz))
      (jet_mono (native_jet_restrict hv hq) (le_max_left _ _))
      (jet_mono hj (le_max_right _ _))
      (jet_mono (native_jet_restrict hv hf) (le_max_left _ _))
      (fun z hz => hp z (hv hz))

end DifferentialGeometry.PDE.RicciFlow
end

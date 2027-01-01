/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeLinearDirection
import OriginalTraceJetsSources

/-! # Higher order interior Schauder bounds -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The constant precedes the metric and the solution. The open
convex region V controls all patches needed near the closure of O. -/
def nativeHigherSchauderContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (V O : Set E),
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
        (∀ z ∈ V, Q z (fderiv ℝ (fderiv ℝ u) z) = f z) → nativeJetBound O L (k + 2) u

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Apply the second order estimate at the bottom of the
induction. The input includes the preceding jet on V, so no
additional loss of radius is necessary inside the induction. -/
theorem native_higher_schauder : nativeHigherSchauderContract := by
  intro E _ _ _ _ V O ho hv hk hs k
  induction k with
  | zero =>
    intro R C hr hc
    obtain ⟨L, hl, h⟩ := native_interior_schauder E V O ho hv hk hs R hr
    refine ⟨L * C, one_le_mul_of_one_le_of_one_le hl hc, ?_⟩
    intro U G hg hd hu hG Q u f he _ hj hf hp
    refine h U G hg hd hu hG u f C (zero_lt_one.trans_le hc) hj ⟨hf.2.1, hf.2.2⟩ ?_
    intro z hz d hm
    have he' := hp z hz
    simpa [he z hz d hm, nativeFrozenTraceMap, nativeMetricTrace] using he'
  | succ k ih =>
    intro R C hr hc
    obtain ⟨B, _, hB⟩ := native_linear_direction E k C hc
    obtain ⟨L, hl, hL⟩ := ih R (max C B) hr (hc.trans (le_max_left _ _))
    refine ⟨max C L, hl.trans (le_max_right _ _), ?_⟩
    intro U G hg hd hu hG Q u f he hq hj hf hp
    have hQ (z) (hz : z ∈ V) : ∃ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        Q z = nativeFrozenTraceMap d := by
      obtain ⟨d, hm⟩ := hd z (hu hz)
      exact ⟨d, he z hz d hm⟩
    refine ⟨jet_mono (native_jet_restrict (subset_closure.trans hs) hj) (le_max_left _ _), ?_⟩
    intro v h₁
    obtain ⟨hF, hE⟩ := hB V Q u f ho hQ hq hj hf hp v h₁
    exact jet_mono (hL U G hg hd hu hG Q _ _ he (jet_mono hq.1 (le_max_left _ _))
      (jet_mono (hj.2 v h₁) (le_max_left _ _)) (jet_mono hF (le_max_right _ _)) hE)
      (le_max_right _ _)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_higher_schauder))

end DifferentialGeometry.PDE.RicciFlow
end

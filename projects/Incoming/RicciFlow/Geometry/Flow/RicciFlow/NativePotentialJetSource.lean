/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceJets

/-! # Higher jets for the differentiated potential source -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The scalar two orders above the desired coefficient jet
determines both the signed trace and all direction sources. -/
def nativePotentialJetSourceContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (k : ℕ) (R C : ℝ), 1 ≤ R → 1 ≤ C → ∃ B : ℝ, C ≤ B ∧
    ∀ (V : Set E) (G Θ : E → E →L[ℝ] E →L[ℝ] ℝ) (u L : E → ℝ), IsOpen V →
      (∀ z ∈ V, ContDiffAt ℝ ∞ G z) →
      (∀ z ∈ V, ∀ v, ‖v‖ ^ 2 ≤ R * G z v v) →
      (∀ z ∈ V, ∀ a b, G z a b = G z b a) →
      (∀ z ∈ V, ∀ a b, Θ z a b = Θ z b a) →
      (∀ z ∈ V, ∀ v, G z v v = Θ z v v +
        (fderiv ℝ (fderiv ℝ u) z v v +
          fderiv ℝ (fderiv ℝ u) z (Complex.I • v) (Complex.I • v)) / 2) →
      nativeJetBound V C (k + 2) u → nativeJetBound V C (k + 1) Θ →
      nativeJetBound V C (k + 1) L →
      ∃ Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ, nativeJetBound V B k Q ∧
        (∀ z ∈ V, ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
          Matrix.of (fun i j => G z (d i) (d j)) = 1 → Q z = nativeFrozenTraceMap d) ∧
        ∀ v : E, ‖v‖ ≤ 1 → nativeJetBound V B k
          (fun z => -(2 * fderiv ℝ L z v) - Q z (fderiv ℝ Θ z v))

open private jet_prod jet_zero jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem corrected_jets (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (k : ℕ) (C : ℝ) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ V : Set E, IsOpen V → ∀ (l : E → ℝ) (A : E → F →L[ℝ] ℝ) (H : E → F),
      nativeJetBound V C k l → nativeJetBound V C k A → nativeJetBound V C k H →
      nativeJetBound V B k (fun z => -(2 * l z) - A z (H z)) := by
  let X := ℝ × (F →L[ℝ] ℝ) × F
  let Φ := fun a : X => -(2 * a.1) - a.2.1 a.2.2
  have hs : ContDiff ℝ ∞ Φ :=
    (contDiff_const.mul contDiff_fst).neg.sub
      ((contDiff_fst.comp contDiff_snd).clm_apply (contDiff_snd.comp contDiff_snd))
  obtain ⟨B, hb, hB⟩ := native_jet_composition E X k (Metric.closedBall 0 C) Φ C
    (isCompact_closedBall _ _) (fun _ _ => hs.contDiffAt) hc
  refine ⟨B, hb, ?_⟩
  intro V ho l A H hl ha hh
  have hj := jet_prod ho hl (jet_prod ho ha hh)
  refine hB V ho _ ?_ hj
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (jet_zero hj).2.1 z hz

/-- Estimate all the directional sources using the same operator.
For k derivatives of a source only k derivatives of the metric
are needed. The scalar on the right uses its preceding jet. -/
theorem native_potential_jet_source : nativePotentialJetSourceContract := by
  intro E _ _ _ k R C hr hc
  have hc' := zero_le_one.trans hc
  obtain ⟨A, _, hA⟩ := native_trace_jets E k R (C + C) hr (hc.trans (le_add_of_nonneg_right hc'))
  have h₁ := le_max_left C A
  have h₂ := le_max_right C A
  obtain ⟨D, _, hD⟩ := corrected_jets E (E →L[ℝ] E →L[ℝ] ℝ) k (max C A) (hc'.trans h₁)
  refine ⟨max (max C A) D, h₁.trans (le_max_left _ _), ?_⟩
  intro V G Θ u L ho hg he hs ht hd hu hΘ hL
  have hG := native_metric_jet_lift E V G Θ u ho hg hs ht hd k C C hc' hc' hu hΘ.1
  obtain ⟨Q, hQ, hf⟩ := hA V G ho hG he hs
  refine ⟨Q, jet_mono hQ (h₂.trans (le_max_left _ _)), hf, ?_⟩
  intro v hv
  have h := hD V ho _ _ _ (jet_mono (hL.2 v hv) h₁) (jet_mono hQ h₂)
    (jet_mono (hΘ.2 v hv) h₁)
  exact jet_mono h (le_max_right (max C A) D)

end DifferentialGeometry.PDE.RicciFlow
end

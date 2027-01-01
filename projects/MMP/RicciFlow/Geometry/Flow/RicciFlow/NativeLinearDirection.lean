/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceJets

/-! # Fixed directions in the variable trace equation -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A single bound works for the corrected source in every
unit direction, without differentiating any frame choice. -/
def nativeLinearDirectionContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (k : ℕ) (C : ℝ), 1 ≤ C → ∃ B : ℝ, 1 ≤ B ∧
    ∀ (V : Set E) (Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
      (u f : E → ℝ), IsOpen V →
      (∀ z ∈ V, ∃ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        Q z = nativeFrozenTraceMap d) →
      nativeJetBound V C (k + 1) Q → nativeJetBound V C (k + 2) u →
      nativeJetBound V C (k + 1) f → (∀ z ∈ V, Q z (fderiv ℝ (fderiv ℝ u) z) = f z) →
      ∀ v : E, ‖v‖ ≤ 1 →
        let F := fun z => fderiv ℝ f z v - fderiv ℝ Q z v (fderiv ℝ (fderiv ℝ u) z)
        let w := fun z => fderiv ℝ u z v
        nativeJetBound V B k F ∧ ∀ z ∈ V, Q z (fderiv ℝ (fderiv ℝ w) z) = F z

open private direction_hessian from RicciFlow.Geometry.Flow.RicciFlow.NativeAffineCommutation
open private derivative_jets from RicciFlow.Geometry.Flow.RicciFlow.NativeMetricJetLift
open private jet_prod jet_zero jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem corrected_jets (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (k : ℕ) (C t : ℝ) (hc : 0 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ V : Set E, IsOpen V → ∀ (l : E → ℝ) (A : E → F →L[ℝ] ℝ) (H : E → F),
      nativeJetBound V C k l → nativeJetBound V C k A → nativeJetBound V C k H →
      nativeJetBound V B k (fun z => t * l z - A z (H z)) := by
  let X := ℝ × (F →L[ℝ] ℝ) × F
  let K := Metric.closedBall (0 : X) C
  let Φ := fun a : X => t * a.1 - a.2.1 a.2.2
  have hs : ∀ z ∈ K, ContDiffAt ℝ ∞ Φ z := fun z _ =>
    (contDiffAt_const.mul contDiffAt_fst).sub
      ((contDiffAt_fst.comp z contDiffAt_snd).clm_apply (contDiffAt_snd.comp z contDiffAt_snd))
  obtain ⟨B, _, hB⟩ := native_jet_composition E X k K Φ C (isCompact_closedBall _ _) hs hc
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro V ho l A H hl ha hh
  have hj := jet_prod ho hl (jet_prod ho ha hh)
  refine jet_mono (hB V ho _ ?_ hj) (le_max_right _ _)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (jet_zero hj).2.1 z hz

private theorem derivative_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (u f : E → ℝ) (z v : E)
    (hq : DifferentiableAt ℝ Q z) (hu : ContDiffAt ℝ ∞ u z)
    (d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (hd : Q z = nativeFrozenTraceMap d)
    (he : ∀ᶠ x in 𝓝 z, Q x (fderiv ℝ (fderiv ℝ u) x) = f x) :
    Q z (fderiv ℝ (fderiv ℝ (fun x => fderiv ℝ u x v)) z) =
      fderiv ℝ f z v - fderiv ℝ Q z v (fderiv ℝ (fderiv ℝ u) z) := by
  let H := fderiv ℝ (fderiv ℝ u)
  have hh : DifferentiableAt ℝ H z :=
    ((hu.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp)).differentiableAt_one
  have h : (fun x => Q x (H x)) =ᶠ[𝓝 z] f := he
  have hf := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hq hh] at hf
  have dv : nativeAffineJet (fun _ : E => v) 0 :=
    ⟨fun x => hasFDerivAt_const v x, fun _ => by simp⟩
  have hs (a : E) : fderiv ℝ (fderiv ℝ (fun x => fderiv ℝ u x v)) z a a =
      fderiv ℝ H z v a a := by
    simpa only [H, zero_apply, map_zero, add_zero] using
      direction_hessian u z hu (fun _ => v) 0 dv a
  rw [← hf, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_sub_cancel_right, hd]
  simp [nativeFrozenTraceMap, hs]

/-- Subtract the differentiated coefficient acting on the
original Hessian. Its jet is available before raising the order. -/
theorem native_linear_direction : nativeLinearDirectionContract := by
  intro E _ _ _ k C hc
  have hc' := zero_le_one.trans hc
  obtain ⟨B, hb, hB⟩ := corrected_jets E (E →L[ℝ] E →L[ℝ] ℝ) k C 1 hc'
  refine ⟨B, hb, ?_⟩
  intro V Q u f ho hd hq hu hf he v hv F w
  refine ⟨?_, ?_⟩
  · have hh := derivative_jets ho hc' (derivative_jets ho hc' hu)
    simpa only [one_mul] using hB V ho _ _ _ (hf.2 v hv) (hq.2 v hv) hh
  intro z hz
  obtain ⟨d, hd'⟩ := hd z hz
  exact derivative_trace Q u f z v (((jet_zero hq).1 z hz).differentiableAt (by simp))
    ((jet_zero hu).1 z hz) d hd' (eventually_of_mem (ho.mem_nhds hz) he)

end DifferentialGeometry.PDE.RicciFlow
end

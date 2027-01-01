/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscNormalize
import OriginalDiscImmersionSources

/-! # The projected metric for every disc direction -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The projected metric is continuous on the full open ball.
One frame at its center suffices for all permitted directions
and for the common time equation. -/
def nativeDiscProjectedMetricContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Z : E → E) (s : E → ℂ) (b : E → E) (U : Set E)
    (f D : ℝ → E → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (a : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x : E) (r t : ℝ),
    let W := ball x (2 * r)
    nativeDiscSectionBranch Z s b W → MapsTo Z W U →
    nativeDiscLocalFlow f D G a U t → ContinuousOn G U →
    (∀ p ∈ U, ContDiffAt ℝ 2 (f t) p ∧ ∀ v, G p v v = nativeDiscLevi (f t) p v) →
    0 < r →
    let B := fun y => nativeDiscForm (G (Z y)) (fderiv ℂ Z y)
    ContinuousOn B W ∧ ContDiffOn ℝ 2 (f t ∘ Z) W ∧
    (∀ y ∈ W, (∀ v w, B y v w = B y w v) ∧ (∀ v, v ≠ 0 → 0 < B y v v) ∧
      ∀ v, B y v v = nativeDiscLevi (f t ∘ Z) y v) ∧
    ∃ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Matrix.of (fun i j => B x (e i) (e j)) = 1 ∧
      ∀ v : E, ‖v‖ ≤ r →
      let w := fun z : ℂ => x + z • v
      let H := fun z => Matrix.of (fun i j => B (w z) (e i) (e j))
      nativeDiscEvolution (fun l z => f l (Z (w z))) (fun l z => D l (Z (w z))) t
        (fun z => Real.log (H z).det)

private theorem form_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U W : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Z : E → E}
    (hg : ContinuousOn G U) (hz : AnalyticOnNhd ℂ Z W) (hm : MapsTo Z W U) :
    ContinuousOn (fun y => nativeDiscForm (G (Z y)) (fderiv ℂ Z y)) W := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hc := hg.comp hz.continuousOn hm
  have hk := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).continuous.comp_continuousOn
    hz.fderiv.continuousOn
  have hf := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous
  exact hf.comp_continuousOn ((hf.comp_continuousOn (hc.clm_comp hk)).clm_comp hk)

/-- The derivative is used twice in the tensor pullback.
Only after the continuous positive field is constructed do
we choose one normalized basis at x. -/
theorem native_disc_projected_metric : nativeDiscProjectedMetricContract := by
  intro E _ _ _ Z s b U f D G a x r t W hz hm hflow hg hlevi hr B
  have hp (y : E) (hy : y ∈ W) : (∀ v w, B y v w = B y w v) ∧
      (∀ v, v ≠ 0 → 0 < B y v v) ∧ ∀ v, B y v v = nativeDiscLevi (f t ∘ Z) y v := by
    obtain ⟨_, hh⟩ := hflow.2
    obtain ⟨hs, hpos, _⟩ := hh _ (hm hy)
    have hi := (native_disc_immersion Z s b W hz y hy).1
    obtain ⟨hc, he⟩ := hlevi _ (hm hy)
    have hl := (native_disc_pullback Z (f t) y (hz.2.1 y hy).contDiffAt hc).2
    refine ⟨fun v w => hs _ _, ?_, fun v => (he _).trans (hl v).symm⟩
    intro v hv
    exact hpos (fderiv ℂ Z y v) (fun h => hv (hi (h.trans (map_zero _).symm)))
  refine ⟨form_continuous hg hz.2.1 hm, ?_, hp, ?_⟩
  · intro y hy
    exact (native_disc_pullback Z (f t) y (hz.2.1 y hy).contDiffAt
      (hlevi _ (hm hy)).1).1.contDiffWithinAt
  · have hx : x ∈ W := mem_ball_self (by positivity)
    obtain ⟨e, he⟩ := native_disc_normalize (B x) (hp x hx).1 (hp x hx).2.1
    exact ⟨e, he, fun v hv =>
      native_disc_branch_evolution Z s b U f D G a e x v r t hz hm hflow hv hr⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_projected_metric))

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscConstants
import OriginalDiscTransferSources

/-! # Radius and compact containment from the projection height -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Use the continuous projection height q, with compact positive
superlevels on the open sheet. No compactness at q=0 is needed.
The area regularity hypotheses apply on the closed radial constraint. -/
def nativeDiscSheetContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (q : X → ℝ) (V : ℝ → X → E → ℝ) (u : ℝ → X → ℝ) (m p : ℕ)
    (K A b C M d κ c : ℝ),
    0 < κ → c ∈ Ioc (0 : ℝ) 1 → nativeDiscParameters m p K A b C M d κ c →
    Continuous q → (∀ x, q x ∈ Ioc (0 : ℝ) 1) →
    (∀ r : ℝ, 0 < r → IsCompact {x | r ≤ q x}) →
    ContinuousOn (Function.uncurry u) (Ioc 0 b ×ˢ univ) →
    (∀ t ∈ Ioc 0 b, ∀ x, 1 - κ * Real.log (q x) ≤ u t x) →
    let R := fun x => c * q x ^ p
    ContinuousOn (fun a : ℝ × X × E => V a.1 a.2.1 a.2.2)
      {a | a.1 ∈ Icc 0 b ∧ ‖a.2.2‖ ≤ R a.2.1} →
    (∀ t ∈ Icc 0 b, ∀ x, V t x 0 = 0) →
    (∀ t ∈ Ioc 0 b, ∀ x v, ‖v‖ ≤ R x → V t x v ≤ M) →
    nativeDiscFamily R V u m K A b M

/-- Choose the compact superlevel after the height threshold.
The same radial boundary estimate applies to every center. -/
theorem native_disc_family : nativeDiscSheetContract := by
  intro X E _ _ q V u m p K A b C M d κ c hk hc hpar hq hq' hcomp huc hu R hv h0 hM
  have h := hpar.1
  have hA : 0 ≤ A := by linarith only [h.2.2.1]
  have hf := (native_disc_constants m p b C M d κ c h.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 hk hc.1).2 K A hpar
  refine ⟨h.1, h.2.1, hA, continuous_const.mul (hq.pow p), ?_, huc, ?_, ?_, hv, h0, hM, ?_⟩
  · intro x
    have hp := pow_pos (hq' x).1 p
    exact ⟨mul_pos hc.1 hp, (mul_le_of_le_one_right hc.1.le
      (pow_le_one₀ (hq' x).1.le (hq' x).2)).trans hc.2⟩
  · exact fun t ht x => (hf (q x) t (u t x) (hq' x) ht (hu t ht x)).1
  · intro a
    refine ⟨_, hcomp (Real.exp ((1 - a) / κ)) (Real.exp_pos _), ?_⟩
    intro t ht x hx
    change Real.exp ((1 - a) / κ) ≤ q x
    have hlog : (1 - a) / κ ≤ Real.log (q x) :=
      (div_le_iff₀ hk).mpr (by linarith only [hu t ht x, hx])
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (hq' x).1)
  · intro t ht x
    unfold nativeDiscLogWeight R
    exact (hf (q x) t (u t x) (hq' x) ht (hu t ht x)).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_family))

end DifferentialGeometry.PDE.RicciFlow
end

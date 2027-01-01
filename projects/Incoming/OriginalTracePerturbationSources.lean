/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeTracePerturbation
import OriginalFlatSchauderSources

/-! # Small oscillation in the actual trace operator -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The constants are chosen before the frame, the region, the
coefficient and the test. Only the frozen frame has to be supplied. -/
def nativeVariableSchauderContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (D : ℝ), 1 ≤ D →
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ ∀ (L : E ≃L[ℝ] E),
      ‖(L : E →L[ℝ] E)‖ ≤ D → ‖(L.symm : E →L[ℝ] E)‖ ≤ D →
      let e := (stdOrthonormalBasis ℝ E).toBasis.map L.toLinearEquiv
      ∀ (V : Set E) (Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ),
        (∀ x ∈ V, ‖nativeFrozenTraceMap e - Q x‖ ≤ δ) →
        (∀ x ∈ V, ∀ y ∈ V, ‖Q x - Q y‖ ≤ δ * Real.sqrt ‖x - y‖) →
        ∀ (u : E → ℝ) (C : ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
          tsupport u ⊆ V → 0 ≤ C → (∀ x, |u x| ≤ C) →
          let f := fun x => Q x (fderiv ℝ (fderiv ℝ u) x)
          (∀ x, |f x| ≤ C) → (∀ x y, |f x - f y| ≤ C * Real.sqrt ‖x - y‖) →
          nativeHessianBound univ (A * C) u

private theorem trace_map_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (e : Module.Basis (Fin m) ℝ E) (u : E → ℝ) (x : E) :
    nativeFrozenTraceMap e (fderiv ℝ (fderiv ℝ u) x) = nativeMetricTrace e x u := by
  simp [nativeFrozenTraceMap, nativeMetricTrace]

/-- Choose the threshold from the uniform linear frame constant
and apply the perturbation estimate for the actual signed trace. -/
theorem native_variable_schauder : nativeVariableSchauderContract := by
  intro E _ _ _ _ D hd
  obtain ⟨A, ha, h⟩ := native_linear_schauder E D hd
  have h₀ := zero_lt_one.trans_le ha
  refine ⟨2 * A, (4 * A)⁻¹, by linarith, by positivity, ?_⟩
  intro L hl hr e V Q hp hq u C hu hk hs hc hb f hf hh
  refine native_trace_perturbation E (nativeFrozenTraceMap e) A ha ?_
    V Q (4 * A)⁻¹ (by positivity) (mul_inv_cancel₀ (by positivity)).le
    hp hq u C hu hk hs hc hb hf hh
  intro w B hw hw' hB hwb g hg hg'
  have he : g = fun x => nativeMetricTrace e x w := funext (trace_map_eq e w)
  rw [he] at hg hg'
  exact h L hl hr w B hw hw' hB hwb hg hg'

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_variable_schauder))

end DifferentialGeometry.PDE.RicciFlow
end

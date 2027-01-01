/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDyadicMoment
import OriginalBoxMassSources

/-! # First moment from an integrable terminal trace -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- Use the original joint action. Only a proper-interval estimate
for the bounded distance test and its regular limit are required. -/
def nativeTraceMomentContract : Prop :=
  ∀ {U : Type*} [MeasurableSpace U] (a T n B R L : ℝ)
    (ν : ℝ → Measure U) (E τ : ℝ → U → ℝ) (H : ℝ → ℝ),
    0 ≤ n → 0 ≤ B → 0 ≤ R →
    (∀ s ∈ Ioo a T, nativeJointTraceBound s T n B ν (E s) τ) →
    (∀ t ∈ Ioo a T, 0 ≤ ∫ x, τ t x ∂ν t) →
    Tendsto H (𝓝[<] T) (𝓝 L) →
    (∀ s ∈ Ioo a T, let b := (s + T) / 2
      Real.sqrt (T - s) * |H b - H s| ≤
        16 * (∫ t in Ioc s b, ∫ x, τ t x ∂ν t) + R * (b - s)) →
    ∀ s ∈ Ioo a T, |H s - L| ≤
      4 * (16 * (n + B * (T - a) / 2) + R) * Real.sqrt (T - s)

/-- Restrict the trace action to the half interval, then telescope.
The coefficient is independent of the terminal pole and the test. -/
theorem native_trace_moment : nativeTraceMomentContract := by
  intro U _ a T n B R L ν E τ H hn hB hR htrace hpos hL hstep s hs
  have ha : 0 ≤ T - a := sub_nonneg.mpr (hs.1.trans hs.2).le
  refine native_dyadic_moment a T (16 * (n + B * (T - a) / 2) + R) L H
    (by positivity) hL ?_ s hs
  intro r hr
  let b := (r + T) / 2
  have hbt : b < T := by unfold b; linarith only [hr.2]
  have hq := sub_pos.mpr hr.2
  have ht := htrace r hr
  have hsub : Ioc r b ⊆ Ioo r T := fun _ h => ⟨h.1, h.2.trans_lt hbt⟩
  have hp : ∀ t ∈ Ioo r T, 0 ≤ ∫ x, τ t x ∂ν t :=
    fun t h => hpos t ⟨hr.1.trans h.1, h.2⟩
  have hi : (∫ t in Ioc r b, ∫ x, τ t x ∂ν t) ≤ n * (T - r) + B * (T - r) ^ 2 / 2 :=
    (setIntegral_mono_set ht.2.2.1 ((ae_restrict_mem measurableSet_Ioo).mono hp)
      (Eventually.of_forall hsub)).trans ht.2.2.2.2.2.2
  have hgap := mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1.le T)
    (mul_nonneg hB hq.le)
  have htime := mul_le_mul_of_nonneg_left (sub_le_sub_left hbt.le r) hR
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hq)
  rw [mul_left_comm (Real.sqrt (T - r)) (16 * (n + B * (T - a) / 2) + R), ← sq,
    Real.sq_sqrt hq.le]
  have h := hstep r hr
  change Real.sqrt (T - r) * |H b - H r| ≤
    16 * (∫ t in Ioc r b, ∫ x, τ t x ∂ν t) + R * (b - r) at h
  linarith only [hi, hgap, htime, h]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_trace_moment))

end DifferentialGeometry.PDE.RicciFlow
end

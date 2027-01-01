/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
import OriginalDeterminantQuadraticSources

/-! # The uniform chart estimate for the volume error -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The quadratic constant is independent of the step, the chart
and the particular data with these bounds. -/
def nativeRatioJetsContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m k : ℕ),
    let Mat := Matrix (Fin m) (Fin m) ℝ
    let D := Mat × (Mat × Mat) × ℝ
    ∀ (K : Set D) (L : ℝ), IsCompact K →
    (∀ z ∈ K, 0 < z.1.det ∧ 0 < z.2.1.1.det ∧ 0 < (z.2.1.1 + z.2.2 • z.2.1.2).det) →
    0 ≤ L → ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Set E, IsOpen U →
      ∀ (H A B : E → Mat) (s : ℝ),
      let f := fun x => (H x, (A x, B x), s)
      MapsTo f U K → nativeJetBound U L k f →
        nativeJetBound U (C * s ^ 2) k (fun x =>
          Real.sqrt (((A x + s • B x).det) / (H x).det) -
            Real.sqrt ((A x).det / (H x).det) -
            s * (Real.sqrt ((A x).det / (H x).det) * (((A x)⁻¹ * B x).trace / 2)))

open private jet_congr jet_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem jet_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {a C : ℝ} {k : ℕ} {f : E → ℝ} (hu : IsOpen U)
    (ha : 0 ≤ a) (hf : nativeJetBound U C k f) :
    nativeJetBound U (C * a) k (fun x => a * f x) := by
  induction k generalizing f with
  | zero =>
    refine ⟨fun x hx => contDiffAt_const.mul (hf.1 x hx), ?_, ?_⟩
    · intro x hx
      rw [norm_mul, Real.norm_eq_abs a, abs_of_nonneg ha, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hf.2.1 x hx) ha
    · intro x hx y hy
      rw [← mul_sub, norm_mul, Real.norm_eq_abs a, abs_of_nonneg ha, mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf.2.2 x hx y hy) ha
  | succ k ih =>
    refine ⟨ih hf.1, fun v hv => jet_congr hu (ih (hf.2 v hv)) ?_⟩
    intro x hx
    have hd := ((jet_zero hf).1 x hx).differentiableAt (by simp)
    dsimp only
    rw [(hd.hasFDerivAt.const_mul a).fderiv]
    rfl

/-- The output bound is quadratic in the step even after taking
mixed derivatives and their half-Hölder seminorms. -/
theorem native_ratio_jets : nativeRatioJetsContract := by
  intro E _ _ m k Mat D K L hK hp hL
  obtain ⟨R, h⟩ := native_ratio_quadratic m
  have hR (z : D) (hz : z ∈ K) : ContDiffAt ℝ ∞ R z := by
    obtain ⟨H, ⟨A, B⟩, s⟩ := z
    obtain ⟨hh, ha, hb⟩ := hp _ hz
    exact (h H A B s hh ha hb).1
  obtain ⟨C, hc, hC⟩ := native_jet_composition E D k K R L hK hR hL
  refine ⟨C, hc, ?_⟩
  intro U hu H A B s f hm hf
  refine jet_congr hu (jet_scale hu (sq_nonneg s) (hC U hu f hm hf)) ?_
  intro x hx
  obtain ⟨hh, ha, hb⟩ := hp _ (hm hx)
  exact (h (H x) (A x) (B x) s hh ha hb).2.symm

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_ratio_jets))

end DifferentialGeometry.PDE.RicciFlow
end

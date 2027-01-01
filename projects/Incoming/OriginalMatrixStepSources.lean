/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMatrixStep
import OriginalJetCompositionSources

/-! # A common lower and quadratic bound from unstepped data -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Matrix

/-- Both estimates use the same constant before all chart choices. -/
def nativeBoundedRatioContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m k : ℕ) (L a : ℝ), 0 < a →
    let Mat := Matrix (Fin m) (Fin m) ℝ
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧
      ∀ U : Set E, IsOpen U → ∀ H A B : E → Mat,
        nativeJetBound U L k H → nativeJetBound U L k A → nativeJetBound U L k B →
        (∀ x ∈ U, a ≤ (H x).det ∧ a ≤ (A x).det ∧ (A x).PosDef) →
        (∀ x ∈ U, ∀ v : Fin m → ℝ, -C * (v ⬝ᵥ (A x *ᵥ v)) ≤ v ⬝ᵥ (B x *ᵥ v)) ∧
        ∀ s ∈ Icc (0 : ℝ) d,
          nativeJetBound U (C * s ^ 2) k (fun x =>
            Real.sqrt ((A x + s • B x).det / (H x).det) -
              Real.sqrt ((A x).det / (H x).det) -
              s * (Real.sqrt ((A x).det / (H x).det) * (((A x)⁻¹ * B x).trace / 2)))

open private jet_zero jet_mono jet_prod jet_congr from
  RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem jet_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {L : ℝ} (hu : IsOpen U) (hL : 0 ≤ L) (k : ℕ) (s : ℝ) (hs : ‖s‖ ≤ L) :
    nativeJetBound U L k (fun _ => s) := by
  induction k generalizing s with
  | zero =>
    exact ⟨fun _ _ => contDiffAt_const, fun _ _ => hs, fun x _ y _ => by
      rw [sub_self, norm_zero]
      exact mul_nonneg hL (Real.sqrt_nonneg _)⟩
  | succ k ih =>
    refine ⟨ih s hs, fun v _ => jet_congr hu (ih 0 (by simpa using hL)) ?_⟩
    intro x _
    simp

/-- Relative lower control and uniform quadratic error in one choice of constants. -/
theorem native_bounded_ratio : nativeBoundedRatioContract := by
  intro E _ _ m k L a ha Mat
  obtain ⟨c, d, K, hc, hd, hd', hk, hp, hm⟩ := native_matrix_step m L a ha
  let N := max L 1
  have hn : 0 ≤ N := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨b, _, h⟩ := native_ratio_jets E m k K N hk hp hn
  refine ⟨max c b, d, le_max_of_le_left hc, hd, ?_⟩
  intro U hu H A B hH hA hB hdet
  have hi (x : E) (hx : x ∈ U) := hm (H x) (A x) (B x)
    ((jet_zero hH).2.1 x hx) ((jet_zero hA).2.1 x hx) ((jet_zero hB).2.1 x hx)
    (hdet x hx).1 (hdet x hx).2.1 (hdet x hx).2.2
  constructor
  · intro x hx v
    have hv : 0 ≤ v ⬝ᵥ (A x *ᵥ v) := by
      simpa only [star_trivial] using
        (hdet x hx).2.2.posSemidef.dotProduct_mulVec_nonneg v
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) hv).trans ((hi x hx).1 v)
  · intro s hs
    have hj : ‖s‖ ≤ N := by
      rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (hs.2.trans hd').trans (le_max_right _ _)
    have hl : L ≤ N := le_max_left _ _
    refine jet_mono (h U hu H A B s (fun ⦃x⦄ hx => (hi x hx).2 s hs) ?_)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    exact jet_prod hu (jet_mono hH hl)
      (jet_prod hu (jet_prod hu (jet_mono hA hl) (jet_mono hB hl))
        (jet_constant hu hn k s hj))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_bounded_ratio))

end DifferentialGeometry.PDE.RicciFlow
end

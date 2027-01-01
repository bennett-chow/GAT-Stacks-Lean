/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRadialLaw

/-! # Simultaneous center and scale discs -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The same disc works for all vectors of norm at most one,
and for every observable smooth in the two joint parameters. -/
def nativeMarginDiscContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (y : E) (s : ℝ) (x d : E) (c e : ℂ), c ≠ 0 → dist x y + ‖c‖ < s →
    let U := {a : E × ℂ | a.2 ≠ 0 ∧ dist a.1 y + ‖a.2‖ < s}
    let L := fun z : ℂ => (x + z • d, c + z * e)
    let A := fun (z : ℂ) (w : E) => x + c • w + z • (d + e • w)
    ∃ R : ℝ, 0 < R ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, L z ∈ U ∧
        ∀ w, A z w = (L z).1 + (L z).2 • w ∧ (‖w‖ ≤ 1 → A z w ∈ Metric.ball y s)) ∧
      ∀ G : E × ℂ → ℝ, ContDiffOn ℝ ∞ G U →
        ContDiffOn ℝ ∞ (G ∘ L) (Metric.ball (0 : ℂ) R)

/-- One law fixed before the chart, direction and observable.
The support statement holds for the entire closed parameter
disc. Regularity has the opposite quantifier order. -/
def nativeDiscLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace E] (ρ π : Measure E) (C : ℝ) : Prop :=
  0 < C ∧ IsProbabilityMeasure π ∧ π ≪ ρ ∧ (∀ᵐ w ∂π, ‖w‖ < 1) ∧
  (∀ a : ℂ, ‖a‖ = 1 → MeasurePreserving (fun w : E => a • w) π π) ∧
  (∀ (x : E) (c : ℂ), c ≠ 0 →
    π.map (fun w => x + c • w) ≤ ENNReal.ofReal ((‖c‖ ^ Module.finrank ℝ E)⁻¹ * C) •
      ρ.restrict (Metric.ball x ‖c‖)) ∧
  ∀ (y : E) (s : ℝ) (f : E → ℂ), AnalyticOnNhd ℂ f (Metric.closedBall y s) →
    (∃ p ∈ Metric.ball y s, f p ≠ 0) →
    let B := Metric.ball y s
    let U := {a : E × ℂ | a.2 ≠ 0 ∧ dist a.1 y + ‖a.2‖ < s}
    (∀ g : E → ℝ, Measurable g → IntegrableOn g B ρ →
      ContDiffOn ℝ ∞ (fun a : E × ℂ => ∫ w, g (a.1 + a.2 • w) ∂π) U) ∧
    ∀ (x d : E) (c e : ℂ), c ≠ 0 → dist x y + ‖c‖ < s →
      let A := fun (z : ℂ) (w : E) => x + c • w + z • (d + e • w)
      ∃ R : ℝ, 0 < R ∧
        let D := Metric.ball (0 : ℂ) R
        (∀ᵐ w ∂π, ∀ z ∈ Metric.closedBall (0 : ℂ) R, A z w ∈ B) ∧
        (∀ z ∈ D, ∀ᵐ w ∂π, f (A z w) ≠ 0) ∧
        ∀ g : E → ℝ, Measurable g → IntegrableOn g B ρ →
          (∀ z ∈ D, Integrable (fun w => g (A z w)) π) ∧
          ContDiffOn ℝ ∞ (fun z => ∫ w, g (A z w) ∂π) D

open Metric

/-- Take a closed parameter disc in the open admissible set.
The strict margin also controls vectors on the unit sphere. -/
theorem native_margin_disc : nativeMarginDiscContract := by
  intro E _ _ y s x d c e hc hfit U L A
  have ho : IsOpen U := (isOpen_ne_fun continuous_snd continuous_const).inter
    (isOpen_lt ((continuous_fst.dist continuous_const).add continuous_snd.norm)
      continuous_const)
  have hl : ContDiff ℝ ∞ L := by unfold L; fun_prop
  have h0 : L 0 ∈ U := by simpa [L, U] using And.intro hc hfit
  obtain ⟨R, hR, hr⟩ := nhds_basis_closedBall.mem_iff.mp
    ((ho.preimage hl.continuous).mem_nhds h0)
  refine ⟨R, hR, ?_, fun G hG => hG.comp hl.contDiffOn fun _ h => hr (ball_subset_closedBall h)⟩
  intro z hz
  have h : L z ∈ U := hr hz
  refine ⟨h, fun w => ?_⟩
  have heq : A z w = (L z).1 + (L z).2 • w := by
    simp only [A, L, smul_add, add_smul, mul_smul]
    abel
  refine ⟨heq, fun hw => ?_⟩
  rw [heq, mem_ball]
  apply lt_of_le_of_lt (dist_triangle _ (L z).1 _)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, add_comm]
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) hw)) h.2

end DifferentialGeometry.PDE.RicciFlow
end

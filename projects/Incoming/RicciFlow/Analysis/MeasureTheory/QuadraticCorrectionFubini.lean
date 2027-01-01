/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.MeasureTheory.ShiftedQuadraticSuperposition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Literal Fubini formula for the nonlinear correction -/
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace MeasureTheory

private def setPairing {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    Lp ℝ 1 μ →L[ℝ] ℝ :=
  (L1.integralCLM (α := α) (E := ℝ) (μ := μ.restrict s)).comp
    (LpToLpRestrictCLM α ℝ ℝ μ 1 s)

private lemma setPairing_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (f : Lp ℝ 1 μ) : setPairing μ s f = ∫ t in s, f t ∂μ := by
  change L1.integralCLM (LpToLpRestrictCLM α ℝ ℝ μ 1 s f) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s f)

/-- An integrable literal product representative identifies the Bochner integral in L1. -/
theorem integral_L1_ae_of_integrable
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : β → Lp ℝ 1 μ) (hf : Integrable f ν)
    (F : β × α → ℝ) (hF : Integrable F (ν.prod μ))
    (hrep : ∀ᵐ r ∂ν, f r =ᵐ[μ] fun t => F (r, t)) :
    (∫ r, f r ∂ν) =ᵐ[μ] fun t => ∫ r, F (r, t) ∂ν := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L1.integrable_coeFn _) hF.integral_prod_right
  intro s _hs _hμs
  rw [← setPairing_apply μ s, ← (setPairing μ s).integral_comp_comm hf]
  calc
    (∫ r, setPairing μ s (f r) ∂ν) = ∫ r, ∫ t in s, F (r, t) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hrep] with r hr
      rw [setPairing_apply]
      exact integral_congr_ae (ae_restrict_of_ae hr)
    _ = ∫ t in s, ∫ r, F (r, t) ∂ν ∂μ :=
      integral_integral_swap (hF.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))

private lemma correction_product_integrable
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    (F : ℝ × X → ℝ) (hF : Measurable F) {C : ℝ}
    (hgrowth : ∀ t x, ‖F (t, x)‖ ≤ C * ‖x‖ ^ 2)
    (u : Lp X 2 (volume : Measure ℝ)) (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ => F (p.2 + p.1, u p.2))
      ((volume.restrict (Ioc a b)).prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => F (p.2 + p.1, u p.2))
      ((volume.restrict (Ioc a b)).prod volume) :=
    (hF.comp_aemeasurable ((measurable_snd.add measurable_fst).aemeasurable.prodMk
      (Lp.aestronglyMeasurable u).aemeasurable.comp_snd)).aestronglyMeasurable
  have hu : Integrable (fun t => ‖u t‖ ^ 2) (volume : Measure ℝ) :=
    (Lp.memLp u).integrable_norm_pow (by norm_num)
  apply ((hu.const_mul C).comp_snd (volume.restrict (Ioc a b))).mono' hm
  filter_upwards with p using hgrowth (p.2 + p.1) (u p.2)

/-- The shifted correction retains its averaged limit and has the literal interval integral. -/
theorem exists_unique_integrated_shifted_quadratic_superposition
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    (F : ℝ × X → ℝ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hzero : ∀ t, F (t, 0) = 0)
    (hbound : ∀ t x y, |F (t, x) - F (t, y)| ≤
      C * (‖x‖ + ‖y‖) * dist x y) :
    ∃! Q : ℝ × Lp X 2 (volume : Measure ℝ) → Lp ℝ 1 (volume : Measure ℝ),
      Continuous Q ∧
      (∀ h u, Q (h, u) =ᵐ[volume] fun t => F (t + h, u t)) ∧
      (∀ h u v, dist (Q (h, u)) (Q (h, v)) ≤
        C * (‖u‖ + ‖v‖) * dist u v) ∧
      (∀ u, Tendsto (fun h : ℝ => h⁻¹ • ∫ r in (0 : ℝ)..h, Q (r, u))
        (𝓝[≠] 0) (𝓝 (Q (0, u)))) ∧
      ∀ (u : Lp X 2 (volume : Measure ℝ)) (a b : ℝ),
        Integrable (fun t => ∫ r in a..b, F (t + r, u t)) volume ∧
        (∫ r in a..b, Q (r, u)) =ᵐ[volume] fun t => ∫ r in a..b, F (t + r, u t) := by
  obtain ⟨Q, ⟨hQc, hQa, hQb, hQavg⟩, hQu⟩ :=
    exists_unique_shifted_quadratic_superposition F hF hC hzero hbound
  have hgrowth (t : ℝ) (x : X) : ‖F (t, x)‖ ≤ C * ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, hzero, sub_zero, norm_zero, add_zero,
      dist_zero_right, pow_two, mul_assoc] using hbound t x 0
  have hI (u : Lp X 2 (volume : Measure ℝ)) (a b : ℝ) :
      (∫ r in a..b, Q (r, u)) =ᵐ[volume] fun t => ∫ r in a..b, F (t + r, u t) := by
    have hc : Continuous (fun r : ℝ => Q (r, u)) :=
      hQc.comp (continuous_id.prodMk continuous_const)
    have he (c d : ℝ) : (∫ r in Ioc c d, Q (r, u)) =ᵐ[volume]
        fun t => ∫ r in Ioc c d, F (t + r, u t) := by
      apply integral_L1_ae_of_integrable volume (volume.restrict (Ioc c d))
        (fun r => Q (r, u)) (hc.intervalIntegrable c d).1
        (fun p : ℝ × ℝ => F (p.2 + p.1, u p.2))
        (correction_product_integrable F hF hgrowth u c d)
      exact Filter.Eventually.of_forall (fun r => hQa r u)
    unfold intervalIntegral
    filter_upwards [Lp.coeFn_sub (∫ r in Ioc a b, Q (r, u)) (∫ r in Ioc b a, Q (r, u)),
      he a b, he b a] with t hsub hab hba
    rw [hsub, Pi.sub_apply, hab, hba]
  refine ⟨Q, ⟨hQc, hQa, hQb, hQavg, ?_⟩, ?_⟩
  · intro u a b
    exact ⟨(L1.integrable_coeFn _).congr (hI u a b), hI u a b⟩
  · intro R hR
    exact hQu R ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1⟩

end MeasureTheory

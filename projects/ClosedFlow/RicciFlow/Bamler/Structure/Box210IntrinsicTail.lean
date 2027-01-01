/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Tail bounds for entropy integrands (generic measure theory for Theorem 15.45 (a))

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5276–5302. Writing `dν = (4πτ)^{-n/2} e^{-f} dg`, the two source bounds `f ≥ -C` and
`∫ e^{-f/2} dg ≤ C` read `f ≥ -C` and `∫ e^{f/2} dν ≤ C'` against `ν` itself. The source then
bounds `∫_A |f| dν` by Cauchy–Schwarz in terms of `ν(A)`. Here the same tail bound is proved
pointwise, by `|x| ≤ C + η⁻¹ + 4η e^{x/2}` for `x ≥ -C` and every `η > 0`, which avoids `L²`.

* `abs_le_add_mul_exp_half`: the pointwise bound.
* `abs_setIntegral_le_of_exp_half`: `|∫_A f dν| ≤ (C + η⁻¹) ν(A) + 4ηC`.
* `abs_integral_sub_setIntegral_le_of_exp_half`: the same bound for `∫ f - ∫_G f`, with `A = Gᶜ`.
* `tendsto_of_forall_approx`: the real-number bookkeeping, with `η` and `ε` chosen from the
  target accuracy.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- **The pointwise tail bound**: for `x ≥ -C` with `C ≥ 0` and `η > 0`,
`|x| ≤ C + η⁻¹ + 4η e^{x/2}`. -/
theorem abs_le_add_mul_exp_half {x C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) (hx : -C ≤ x) :
    |x| ≤ C + η⁻¹ + 4 * η * Real.exp (x / 2) := by
  set a := Real.exp (x / 4) with ha
  have h2 : Real.exp (x / 2) = a * a := by
    rw [ha, ← Real.exp_add]
    ring_nf
  have h1 : x / 4 + 1 ≤ a := Real.add_one_le_exp _
  have hsq : η⁻¹ + 4 * η * (a * a) - 4 * a = (2 * η * a - 1) ^ 2 / η := by
    field_simp
    ring
  have hnn : 0 ≤ (2 * η * a - 1) ^ 2 / η := by positivity
  have hinv : 0 ≤ η⁻¹ := inv_nonneg.2 hη.le
  have hexp : 0 ≤ 4 * η * Real.exp (x / 2) := by positivity
  rw [h2] at hexp ⊢
  rw [abs_le]
  constructor <;> nlinarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {φ : X → ℝ}
  {C : ℝ}

/-- An entropy integrand bounded below with `e^{f/2}` integrable is integrable. -/
theorem integrable_of_exp_half (hC : 0 ≤ C) (hlow : ∀ᵐ y ∂μ, -C ≤ φ y)
    (hint : Integrable (fun y => Real.exp (φ y / 2)) μ) : Integrable φ μ := by
  have hm : AEStronglyMeasurable φ μ := by
    have h1 := (hint.1.aemeasurable.log.const_mul 2).aestronglyMeasurable
    refine h1.congr (Eventually.of_forall fun y => ?_)
    change 2 * Real.log (Real.exp (φ y / 2)) = φ y
    rw [Real.log_exp]
    ring
  refine Integrable.mono' ((integrable_const (C + 1⁻¹)).add (hint.const_mul (4 * 1))) hm ?_
  filter_upwards [hlow] with y hy
  rw [Real.norm_eq_abs]
  exact abs_le_add_mul_exp_half hC one_pos hy

/-- **The tail bound**: `|∫_A f dν| ≤ (C + η⁻¹) ν(A) + 4ηC` when `f ≥ -C` a.e. and
`∫ e^{f/2} dν ≤ C`. -/
theorem abs_setIntegral_le_of_exp_half (hC : 0 ≤ C) {η : ℝ} (hη : 0 < η)
    (hlow : ∀ᵐ y ∂μ, -C ≤ φ y) (hint : Integrable (fun y => Real.exp (φ y / 2)) μ)
    (hE : ∫ y, Real.exp (φ y / 2) ∂μ ≤ C) (A : Set X) :
    |∫ y in A, φ y ∂μ| ≤ (C + η⁻¹) * μ.real A + 4 * η * C := by
  have hg : Integrable (fun y => C + η⁻¹ + 4 * η * Real.exp (φ y / 2)) (μ.restrict A) :=
    (integrable_const _).add (hint.restrict.const_mul _)
  calc |∫ y in A, φ y ∂μ| ≤ ∫ y in A, |φ y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y in A, (C + η⁻¹ + 4 * η * Real.exp (φ y / 2)) ∂μ := by
        refine integral_mono_ae (integrable_of_exp_half hC hlow hint).restrict.abs hg ?_
        filter_upwards [ae_restrict_of_ae hlow] with y hy
        exact abs_le_add_mul_exp_half hC hη hy
    _ = (C + η⁻¹) * μ.real A + 4 * η * ∫ y in A, Real.exp (φ y / 2) ∂μ := by
        rw [integral_add (integrable_const _) (hint.restrict.const_mul _), integral_const,
          integral_const_mul, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
    _ ≤ (C + η⁻¹) * μ.real A + 4 * η * C := by
        gcongr
        exact (setIntegral_le_integral hint
          (Eventually.of_forall fun y => (Real.exp_pos _).le)).trans hE

/-- **The tail bound off a good set**: `|∫ f dν - ∫_G f dν| ≤ (C + η⁻¹) ν(Gᶜ) + 4ηC`. -/
theorem abs_integral_sub_setIntegral_le_of_exp_half (hC : 0 ≤ C) {η : ℝ} (hη : 0 < η)
    (hlow : ∀ᵐ y ∂μ, -C ≤ φ y) (hint : Integrable (fun y => Real.exp (φ y / 2)) μ)
    (hE : ∫ y, Real.exp (φ y / 2) ∂μ ≤ C) {G : Set X} (hG : MeasurableSet G) :
    |(∫ y, φ y ∂μ) - ∫ y in G, φ y ∂μ| ≤ (C + η⁻¹) * μ.real Gᶜ + 4 * η * C := by
  rw [← integral_add_compl hG (integrable_of_exp_half hC hlow hint), add_sub_cancel_left]
  exact abs_setIntegral_le_of_exp_half hC hη hlow hint hE Gᶜ

/-- **The bookkeeping**: if for all `η, ε > 0` eventually
`|a_k - a| ≤ 2((C + η⁻¹)(2ε) + 4ηC) + ε`, then `a_k → a`. -/
theorem tendsto_of_forall_approx {a : ℕ → ℝ} {b : ℝ} (hC : 0 ≤ C)
    (h : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, |a k - b| ≤ 2 * ((C + η⁻¹) * (2 * ε) + 4 * η * C) + ε) :
    Tendsto a atTop (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set η := δ / (32 * (C + 1)) with hηdef
  have hη : 0 < η := by positivity
  set B := C + η⁻¹ with hB
  have hBn : 0 ≤ B := by positivity
  set ε := δ / (4 * (4 * B + 1)) with hεdef
  have hε : 0 < ε := by positivity
  filter_upwards [h η hη ε hε] with k hk
  rw [Real.dist_eq]
  have h1 : 8 * η * C ≤ δ / 4 := by
    rw [hηdef]
    rw [show 8 * (δ / (32 * (C + 1))) * C = δ / 4 * (C / (C + 1)) by field_simp; ring]
    have : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    nlinarith
  have h2 : (4 * B + 1) * ε = δ / 4 := by
    rw [hεdef]
    field_simp
  nlinarith

end RicciFlow.Bamler.Structure

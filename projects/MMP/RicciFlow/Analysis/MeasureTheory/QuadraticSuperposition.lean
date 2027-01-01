/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.L2Space

/-! # Quadratic superposition from Bochner L2 into L1 -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace MeasureTheory

private lemma norm_product_integral_le {Ω X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (u : Lp X 2 μ) (v : Lp Y 2 μ) :
    (∫ t, ‖u t‖ * ‖v t‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  let a := (Lp.memLp u).norm.toLp (fun t => ‖u t‖)
  let b := (Lp.memLp v).norm.toLp (fun t => ‖v t‖)
  have ha : a =ᵐ[μ] fun t => ‖u t‖ := MemLp.coeFn_toLp _
  have hb : b =ᵐ[μ] fun t => ‖v t‖ := MemLp.coeFn_toLp _
  have han : ‖a‖ = ‖u‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.norm_def]
  have hbn : ‖b‖ = ‖v‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable v), Lp.norm_def]
  have he : (∫ t, ‖u t‖ * ‖v t‖ ∂μ) = ⟪a, b⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha, hb] with t hat hbt
    simp only [Real.inner_apply, hat, hbt]
  rw [he, ← han, ← hbn]
  exact real_inner_le_norm _ _

/-- A measurable quadratic increment bound produces the unique continuous L2-to-L1 map. -/
theorem exists_unique_quadratic_superposition
    {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    (F : Ω × X → ℝ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hzero : ∀ t, F (t, 0) = 0)
    (hbound : ∀ t x y, |F (t, x) - F (t, y)| ≤
      C * (‖x‖ + ‖y‖) * dist x y) :
    ∃! Q : Lp X 2 μ → Lp ℝ 1 μ,
      (∀ u, Q u =ᵐ[μ] fun t => F (t, u t)) ∧
      (∀ u v, dist (Q u) (Q v) ≤ C * (‖u‖ + ‖v‖) * dist u v) ∧
      Continuous Q := by
  have hi (u : Lp X 2 μ) : Integrable (fun t => F (t, u t)) μ := by
    have hm : AEStronglyMeasurable (fun t => F (t, u t)) μ :=
      (hF.comp_aemeasurable
        (aemeasurable_id.prodMk (Lp.aestronglyMeasurable u).aemeasurable)).aestronglyMeasurable
    apply (((Lp.memLp u).norm.integrable_mul (Lp.memLp u).norm).const_mul C).mono' hm
    filter_upwards with t
    simpa only [Real.norm_eq_abs, hzero, sub_zero, norm_zero, add_zero, dist_zero_right,
      mul_assoc, Pi.mul_apply] using hbound t (u t) 0
  let Q : Lp X 2 μ → Lp ℝ 1 μ := fun u => (hi u).toL1 (fun t => F (t, u t))
  have hQa (u : Lp X 2 μ) : Q u =ᵐ[μ] fun t => F (t, u t) := (hi u).coeFn_toL1
  have hQb (u v : Lp X 2 μ) : dist (Q u) (Q v) ≤ C * (‖u‖ + ‖v‖) * dist u v := by
    have hu : Integrable (fun t => ‖u t‖ * ‖(u - v) t‖) μ :=
      (Lp.memLp u).norm.integrable_mul (Lp.memLp (u - v)).norm
    have hv : Integrable (fun t => ‖v t‖ * ‖(u - v) t‖) μ :=
      (Lp.memLp v).norm.integrable_mul (Lp.memLp (u - v)).norm
    have hiuv : Integrable (fun t => C * (‖u t‖ + ‖v t‖) * ‖(u - v) t‖) μ := by
      convert (hu.add hv).const_mul C using 1
      funext t
      dsimp only [Pi.add_apply, Pi.mul_apply]
      ring
    rw [L1.dist_eq_integral_dist]
    calc
      _ ≤ ∫ t, C * (‖u t‖ + ‖v t‖) * ‖(u - v) t‖ ∂μ := by
        have hid : Integrable (fun t => dist (Q u t) (Q v t)) μ := by
          simpa only [dist_eq_norm, Pi.sub_apply] using
            ((L1.integrable_coeFn (Q u)).sub (L1.integrable_coeFn (Q v))).norm
        apply integral_mono_ae hid hiuv
        filter_upwards [hQa u, hQa v, Lp.coeFn_sub u v] with t huq hvq hs
        rw [huq, hvq, hs, Pi.sub_apply, Real.dist_eq]
        simpa only [dist_eq_norm] using hbound t (u t) (v t)
      _ = C * ((∫ t, ‖u t‖ * ‖(u - v) t‖ ∂μ) +
          ∫ t, ‖v t‖ * ‖(u - v) t‖ ∂μ) := by
        rw [← integral_add hu hv, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with t
        ring
      _ ≤ C * (‖u‖ * ‖u - v‖ + ‖v‖ * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (norm_product_integral_le u (u - v))
            (norm_product_integral_le v (u - v))) hC
      _ = _ := by rw [dist_eq_norm]; ring
  have hQc : Continuous Q := by
    apply continuous_iff_continuousAt.mpr
    intro u
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh : Tendsto (fun v : Lp X 2 μ => C * (‖v‖ + ‖u‖) * dist v u)
        (𝓝 u) (𝓝 (0 : ℝ)) := by
      have hc : Continuous (fun v : Lp X 2 μ => C * (‖v‖ + ‖u‖) * dist v u) :=
        (continuous_const.mul (continuous_norm.add continuous_const)).mul
          (continuous_id.dist continuous_const)
      simpa only [dist_self, mul_zero] using hc.tendsto u
    exact squeeze_zero (fun _ => dist_nonneg) (fun v => hQb v u) hh
  refine ⟨Q, ⟨hQa, hQb, hQc⟩, ?_⟩
  intro R hR
  funext u
  exact Lp.ext ((hR.1 u).trans (hQa u).symm)

end MeasureTheory

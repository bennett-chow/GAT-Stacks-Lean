/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RicciFlow.Geometry.Flow.RicciFlow.NativeSwapChords

/-! # Estimates for all pairs of scalar averages -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The segment inequality holds for almost every pair. The
energy estimate uses each fixed displacement. Only the mean U
needs continuity on the entire parameter disc. -/
def nativeDiscAveragesContract : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (R M : ℝ) (g : ℂ → X → ℝ) (L : ℂ → ℂ → X → ℝ),
    let D := Metric.ball (0 : ℂ) R
    let σ := volume.restrict D
    let U := fun b => ∫ w, g b w ∂μ
    (∀ b ∈ D, Integrable (g b) μ) → ContinuousOn U D →
    (∀ e, Measurable (fun a : ℂ × X => L a.1 e a.2)) →
    (∀ b e w, 0 ≤ L b e w) →
    (∀ b ∈ D, ∀ e : ℂ, Integrable (L b e) μ ∧ (∫ w, L b e w ∂μ) ≤ ‖e‖ ^ 2 * M) →
    (∀ᵐ a ∂σ.prod σ, ∀ᵐ w ∂μ, (g a.2 w - g a.1 w) ^ 2 ≤
      ∫ t in Icc (0 : ℝ) 1, L (a.1 + (t : ℂ) * (a.2 - a.1)) (a.2 - a.1) w) →
    ∀ a ∈ D, ∀ b ∈ D, (U b - U a) ^ 2 ≤ ‖b - a‖ ^ 2 * M

private theorem average_chord {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (g : X → ℝ) (F : ℝ → X → ℝ) (C : ℝ)
    (hg : Integrable g μ) (hm : Measurable (Function.uncurry F))
    (hn : ∀ t w, 0 ≤ F t w)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (F t) μ ∧ (∫ w, F t w ∂μ) ≤ C)
    (hs : ∀ᵐ w ∂μ, g w ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, F t w) :
    (∫ w, g w ∂μ) ^ 2 ≤ C := by
  let τ := volume.restrict (Icc (0 : ℝ) 1)
  have hτ : IsFiniteMeasure τ := by unfold τ; infer_instance
  have hae : ∀ᵐ t ∂τ, t ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hi : Integrable (Function.uncurry F) (τ.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨hae.mono (fun t h => (ht t h).1), ?_⟩
    refine Integrable.of_bound hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      C ?_
    filter_upwards [hae] with t h
    change ‖∫ w, ‖F t w‖ ∂μ‖ ≤ C
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn t _)]
    rw [abs_of_nonneg (integral_nonneg (hn t))]
    exact (ht t h).2
  let m := ∫ w, g w ∂μ
  have h := integral_mono_ae ((hg.const_mul (2 * m)).sub (integrable_const (m ^ 2)))
    hi.integral_prod_right (hs.mono fun w hw => by
      change 2 * m * g w - m ^ 2 ≤ _
      exact le_trans (show 2 * m * g w - m ^ 2 ≤ g w ^ 2 by
        nlinarith only [sq_nonneg (g w - m)]) hw)
  simp only [Pi.sub_apply, Function.uncurry] at h
  rw [integral_sub (hg.const_mul _) (integrable_const _), integral_const_mul,
    ← integral_integral_swap (f := F) hi] at h
  have hk := integral_mono_ae hi.integral_prod_left (integrable_const C)
    (hae.mono fun t ht' => (ht t ht').2)
  simpa [m, τ, Measure.real, show ∀ b : ℝ, 2 * b * b - b ^ 2 = b ^ 2 by
    intro b; ring] using h.trans hk

/-- Use the bounded mean energy on every intermediate slice
of each good segment. On the open parameter product the two
continuous real bounds compare everywhere by full support. -/
theorem native_disc_averages : nativeDiscAveragesContract := by
  intro X _ μ _ R M g L D σ U hi hc hm hn ht hs
  let B := D ×ˢ D
  let ρ := (volume : Measure ℂ).prod (volume : Measure ℂ)
  let P := fun a : ℂ × ℂ => (U a.2 - U a.1) ^ 2
  let Q := fun a : ℂ × ℂ => ‖a.2 - a.1‖ ^ 2 * M
  have hB : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hP : ContinuousOn P B := by
    have h1 : ContinuousOn (fun a : ℂ × ℂ => U a.1) B :=
      hc.comp continuous_fst.continuousOn (fun _ h => h.1)
    have h2 : ContinuousOn (fun a : ℂ × ℂ => U a.2) B :=
      hc.comp continuous_snd.continuousOn (fun _ h => h.2)
    exact (h2.sub h1).pow 2
  have hQ : ContinuousOn Q B := by unfold Q; fun_prop
  have he : (fun a => max (P a) (Q a)) =ᵐ[ρ.restrict B] Q := by
    have hρ : σ.prod σ = ρ.restrict B := Measure.prod_restrict D D
    rw [hρ] at hs
    filter_upwards [hs, ae_restrict_mem hB.measurableSet] with a ha hab
    apply max_eq_right
    let e := a.2 - a.1
    let b := fun t : ℝ => a.1 + (t : ℂ) * e
    have hb (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : b t ∈ D :=
      (convex_ball (0 : ℂ) R).add_smul_sub_mem hab.1 hab.2 h
    have hme : Measurable (fun q : ℝ × X => L (b q.1) e q.2) :=
      (hm e).comp (((show Continuous b by unfold b; fun_prop).measurable.comp
        measurable_fst).prodMk measurable_snd)
    have hh := average_chord (μ := μ) (fun w => g a.2 w - g a.1 w)
      (fun t w => L (b t) e w) (Q a) ((hi _ hab.2).sub (hi _ hab.1)) hme
      (fun t => hn (b t) e) (fun t h => ht _ (hb t h) e) ha
    rw [integral_sub (hi _ hab.2) (hi _ hab.1)] at hh
    exact hh
  intro a ha b hb
  exact max_eq_right_iff.mp (ρ.eqOn_open_of_ae_eq he hB (hP.sup hQ) hQ
    (show (a, b) ∈ B from ⟨ha, hb⟩))

end DifferentialGeometry.PDE.RicciFlow
end

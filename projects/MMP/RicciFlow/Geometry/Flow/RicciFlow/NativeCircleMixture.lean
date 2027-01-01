/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RicciFlow.Geometry.Flow.RicciFlow.NativeDeficitOverlap

/-! # Circle defects of scalar mixtures -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The individual circle defects are eventually nonnegative.
Only the scalar values are bounded, on a common small disc.
The limiting second differences need no dominating function. -/
def nativeCircleMixtureContract : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℂ → ℝ) (L : X → ℝ) (b : ℝ), Measurable (Function.uncurry g) →
    Measurable L → (∀ᵐ w ∂μ, 0 ≤ L w) →
    (∃ R M : ℝ, 0 < R ∧ ∀ᵐ w ∂μ, ∀ z : ℂ, ‖z‖ < R → |g w z| ≤ M) →
    let J := fun r w => Real.circleAverage (fun z => g w z - g w 0) 0 r
    let V := fun z => ∫ w, g w z ∂μ
    (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ w ∂μ, 0 ≤ J r w) →
    (∀ᵐ w ∂μ, Tendsto (fun r => J r w / r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (L w))) →
    Tendsto (fun r => Real.circleAverage (fun z => V z - V 0) 0 r / r ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 b) →
    Integrable L μ ∧ (∫ w, L w ∂μ) ≤ b

variable {X : Type*} [MeasurableSpace X]

/-- Measurability under integration in the angular variable is
valid even where the underlying function is not bounded. -/
theorem native_circle_measurable {g : X → ℂ → ℝ}
    (hg : Measurable (Function.uncurry g)) (r : ℝ) :
    Measurable (fun w => Real.circleAverage (g w) 0 r) := by
  let τ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let G := fun a : X × ℝ => g a.1 (circleMap 0 r a.2)
  have hG : Measurable G :=
    hg.comp (measurable_fst.prodMk ((continuous_circleMap _ _).measurable.comp measurable_snd))
  have h := (hG.stronglyMeasurable.integral_prod_right' (ν := τ)).measurable
  simp only [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    smul_eq_mul]
  exact measurable_const.mul h

private theorem mixture_fubini {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℂ → ℝ} (hg : Measurable (Function.uncurry g)) {R M r : ℝ}
    (hb : ∀ᵐ w ∂μ, ∀ z : ℂ, ‖z‖ < R → |g w z| ≤ M) (hr : 0 < r) (hrR : r < R) :
    let J := fun w => Real.circleAverage (fun z => g w z - g w 0) 0 r
    let V := fun z => ∫ w, g w z ∂μ
    Integrable J μ ∧ (∫ w, J w ∂μ) = Real.circleAverage (fun z => V z - V 0) 0 r := by
  intro J V
  let τ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let G := fun w θ => g w (circleMap 0 r θ) - g w 0
  have hτ : IsFiniteMeasure τ := by unfold τ; infer_instance
  have hm : Measurable (Function.uncurry G) :=
    (hg.comp (measurable_fst.prodMk ((continuous_circleMap _ _).measurable.comp
      measurable_snd))).sub (hg.comp (measurable_fst.prodMk measurable_const))
  have hθ (θ : ℝ) : ‖circleMap 0 r θ‖ < R := by
    rwa [norm_circleMap_zero, abs_of_pos hr]
  have h0 : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; exact hr.trans hrR
  have hi : Integrable (Function.uncurry G) (μ.prod τ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (M + M) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb] with a ha
    change ‖g a.1 (circleMap 0 r a.2) - g a.1 0‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (Real.norm_eq_abs _).trans_le (ha _ (hθ _))
    · exact (Real.norm_eq_abs _).trans_le (ha 0 h0)
  have hj (z : ℂ) (hz : ‖z‖ < R) : Integrable (fun w => g w z) μ :=
    Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      M (hb.mono fun _ hw => (Real.norm_eq_abs _).trans_le (hw z hz))
  unfold J
  simp only [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    smul_eq_mul]
  refine ⟨hi.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap (f := G) hi]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun θ => integral_sub (hj _ (hθ θ)) (hj _ h0))

/-- Take the scalar upper limit after interchanging bounded
integrals. Apply Fatou at every strict upper bound. -/
theorem native_circle_mixture : nativeCircleMixtureContract := by
  intro X _ μ _ g L b hg hm hn hb J V hp ht hl
  obtain ⟨R, M, hR, hM⟩ := hb
  have aux (c : ℝ) (hc : b < c) : Integrable L μ ∧ (∫ w, L w ∂μ) ≤ c := by
    refine native_lower_fatou μ (𝓝[>] (0 : ℝ)) (fun r w => J r w / r ^ 2)
      L c hm hn ?_ (ht.mono fun w hw => ⟨L w, le_rfl, hw⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR),
      hp, hl.eventually (gt_mem_nhds hc)] with r hr hrR hp' hlim
    obtain ⟨hi, he⟩ := mixture_fubini hg hM (r := r) hr hrR
    refine ⟨hi.div_const _, hp'.mono (fun w hw => div_nonneg hw (sq_nonneg _)), ?_⟩
    rw [integral_div, show (∫ w, J r w ∂μ) = _ from he]
    exact le_of_lt hlim
  exact ⟨(aux (b + 1) (lt_add_one _)).1,
    le_of_forall_gt_imp_ge_of_dense (fun c hc => (aux c hc).2)⟩

end DifferentialGeometry.PDE.RicciFlow
end

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! A sharp transfer inequality from counting balls in the two orders of integration. -/
noncomputable section
open Set MeasureTheory Metric Function
open scoped ENNReal
namespace Metric

/-- Each source point sends one ball of mass at least a to the target. If the source
mass seen at any target point is at most c, then a μ(A) ≤ c ν(B).
This double integration retains the exact constants. -/
theorem ball_mass_comparison_of_measurable_map
    {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f : X → Y} (hf : Measurable f) (s : ℝ) {a c : ℝ≥0∞}
    (hsmall : ∀ x ∈ A, a ≤ ν (ball (f x) s))
    (hsub : ∀ x ∈ A, ball (f x) s ⊆ B)
    (hcap : ∀ y ∈ B, μ (f ⁻¹' ball y s ∩ A) ≤ c) : a * μ A ≤ c * ν B := by
  classical
  let K (x : X) (y : Y) : ℝ≥0∞ := (ball (f x) s).indicator 1 y
  have hK : Measurable (uncurry K) := by
    let S : Set (X × Y) := {z | dist z.2 (f z.1) < s}
    have hS : MeasurableSet S := measurableSet_lt
      (measurable_snd.dist (hf.comp measurable_fst)) measurable_const
    exact (measurable_const.indicator hS : Measurable (S.indicator (fun _ => (1 : ℝ≥0∞))))
  have hleft (x : X) (hx : x ∈ A) : ∫⁻ y in B, K x y ∂ν = ν (ball (f x) s) := by
    rw [show K x = (ball (f x) s).indicator 1 from rfl,
      lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr (hsub x hx)]
  have hright (y : Y) : ∫⁻ x in A, K x y ∂μ = μ (f ⁻¹' ball y s ∩ A) := by
    have heq : (fun x => K x y) = (f ⁻¹' ball y s).indicator 1 := by
      funext x
      simp only [K, indicator, mem_ball, mem_preimage, dist_comm (f x) y, Pi.one_apply]
    rw [heq, lintegral_indicator_one (hf measurableSet_ball),
      Measure.restrict_apply (hf measurableSet_ball)]
  calc
    a * μ A = ∫⁻ _ in A, a ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in A, ∫⁻ y in B, K x y ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with x hx
      rw [hleft x hx]; exact hsmall x hx
    _ = ∫⁻ y in B, ∫⁻ x in A, K x y ∂μ ∂ν := lintegral_lintegral_swap hK.aemeasurable
    _ ≤ ∫⁻ _ in B, c ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB] with y hy
      rw [hright]; exact hcap y hy
    _ = c * ν B := setLIntegral_const _ _

end Metric

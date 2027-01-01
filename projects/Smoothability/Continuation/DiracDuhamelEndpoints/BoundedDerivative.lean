import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual endpoint limits and integration follow from a bounded continuous interior derivative. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace IndexTheory.SpinCIndex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ContinuousSMul ℝ E] [CompleteSpace E]

/-- A bounded derivative on an open interval gives both genuine one-sided endpoint limits
in the original complete normed target. Neither endpoint value is assumed. -/
theorem exists_endpoint_limits_of_bounded_derivative
    (f f' : ℝ → E) {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ C) :
    ∃ fa fb : E, Tendsto f (𝓝[>] a) (𝓝 fa) ∧ Tendsto f (𝓝[<] b) (𝓝 fb) := by
  have hl : LipschitzOnWith ⟨C, hC⟩ f (Ioo a b) :=
    (convex_Ioo a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht => hbound t ht)
  have huc := hl.uniformContinuousOn
  have hleft : Cauchy (map f (𝓝[Ioo a b] a)) := by
    let : NeBot (𝓝[Ioo a b] a) := left_nhdsWithin_Ioo_neBot hab
    exact (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le huc inf_le_right
  have hright : Cauchy (map f (𝓝[Ioo a b] b)) := by
    let : NeBot (𝓝[Ioo a b] b) := right_nhdsWithin_Ioo_neBot hab
    exact (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le huc inf_le_right
  obtain ⟨fa, hfa⟩ := CompleteSpace.complete hleft
  obtain ⟨fb, hfb⟩ := CompleteSpace.complete hright
  exact ⟨fa, fb, by simpa only [Tendsto, nhdsWithin_Ioo_eq_nhdsGT hab] using hfa,
    by simpa only [Tendsto, nhdsWithin_Ioo_eq_nhdsLT hab] using hfb⟩

/-- A continuous bounded interior derivative is integrable on the whole finite interval;
its integral equals the difference of the derived endpoints and has the expected norm bound. -/
theorem exists_endpoint_limits_integral_of_bounded_derivative
    (f f' : ℝ → E) {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Ioo a b)) (hbound : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ C) :
    ∃ fa fb : E, Tendsto f (𝓝[>] a) (𝓝 fa) ∧ Tendsto f (𝓝[<] b) (𝓝 fb) ∧
      IntervalIntegrable f' volume a b ∧
      (∫ t in a..b, f' t) = fb - fa ∧ ‖fb - fa‖ ≤ C * (b - a) := by
  obtain ⟨fa, fb, hfa, hfb⟩ :=
    exists_endpoint_limits_of_bounded_derivative f f' hab hC hd hbound
  have hi : IntervalIntegrable f' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    exact (integrableOn_const (C := C) (s := Ioo a b) measure_Ioo_lt_top.ne).mono'
      (hc.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hbound t ht)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hd hi hfa hfb
  refine ⟨fa, fb, hfa, hfb, hi, he, ?_⟩
  rw [← he]
  have hbnd : ∀ᵐ t : ℝ, t ∈ uIoc a b → ‖f' t‖ ≤ C := by
    filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)] with t ht
    intro hmem
    exact hbound t (ht.mpr (by simpa only [uIoc_of_le hab.le] using hmem))
  simpa only [abs_of_pos (sub_pos.mpr hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae hbnd

end IndexTheory.SpinCIndex

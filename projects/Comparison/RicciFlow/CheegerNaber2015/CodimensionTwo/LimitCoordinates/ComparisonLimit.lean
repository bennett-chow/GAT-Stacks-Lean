import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.Length

/-! Convergence of intrinsic length distances under uniform relative form comparison. -/
noncomputable section
open Manifold MeasureTheory Filter Set
open scoped ENNReal Manifold Topology
namespace ENNReal

/-- A family of extended nonnegative values converges when it eventually agrees
with the target up to each multiplicative comparison constant greater than one. -/
theorem tendsto_of_eventually_two_sided_mul {J : Type*} {l : Filter J} {u : J → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ C : ℝ, 1 < C → ∀ᶠ i in l, u i ≤ ENNReal.ofReal C * a ∧ a ≤ ENNReal.ofReal C * u i) :
    Tendsto u l (𝓝 a) := by
  let C (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have hC (n : ℕ) : 1 < C n :=
    lt_add_of_pos_right _ (by positivity : 0 < 1 / ((n : ℝ) + 1))
  have hCo : Tendsto C atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hE : Tendsto (fun n => ENNReal.ofReal (C n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp hCo
  have hu : Tendsto (fun n => ENNReal.ofReal (C n) * a) atTop (𝓝 a) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const (b := a) hE (Or.inl one_ne_zero)
  have hl : Tendsto (fun n => (ENNReal.ofReal (C n))⁻¹ * a) atTop (𝓝 a) := by
    have hi := ENNReal.Tendsto.mul_const (b := a) (tendsto_inv_iff.2 hE)
      (Or.inl (by simp : (1 : ℝ≥0∞)⁻¹ ≠ 0))
    simpa only [inv_one, one_mul] using hi
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hh : ∀ᶠ n : ℕ in atTop, b < (ENNReal.ofReal (C n))⁻¹ * a := hl (Ioi_mem_nhds hb)
    obtain ⟨n, hn⟩ := hh.exists
    filter_upwards [h _ (hC n)] with i hi
    apply hn.trans_le
    calc
      _ ≤ (ENNReal.ofReal (C n))⁻¹ * (ENNReal.ofReal (C n) * u i) := mul_le_mul_right hi.2 _
      _ = _ := by
        have hp := ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one (hC n))
        rw [← mul_assoc, ENNReal.inv_mul_cancel hp.ne' ENNReal.ofReal_ne_top, one_mul]
  · intro b hb
    have hh : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C n) * a < b := hu (Iio_mem_nhds hb)
    obtain ⟨n, hn⟩ := hh.exists
    exact (h _ (hC n)).mono fun _ hi => hi.1.trans_lt hn

end ENNReal

namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Uniform multiplicative convergence of the tangent quadratic forms gives convergence
of the path distances without any completeness or smoothness condition on the limiting form. -/
theorem tendsto_quadraticLengthEDist_of_relative_bounds {J : Type*} {l : Filter J}
    (P : J → ∀ z : M, TangentSpace I z → ℝ) (Q : ∀ z : M, TangentSpace I z → ℝ)
    (h : ∀ C : ℝ, 1 < C → ∀ᶠ i in l, ∀ z v,
      P i z v ≤ C ^ 2 * Q z v ∧ Q z v ≤ C ^ 2 * P i z v) (x y : M) :
    Tendsto (fun i => quadraticLengthEDist I (P i) x y) l (𝓝 (quadraticLengthEDist I Q x y)) := by
  apply ENNReal.tendsto_of_eventually_two_sided_mul
  intro C hC
  filter_upwards [h C hC] with i hi
  exact ⟨quadraticLengthEDist_le_mul_of_le I (lt_trans zero_lt_one hC) (fun z v => (hi z v).1) x y,
    quadraticLengthEDist_le_mul_of_le I (lt_trans zero_lt_one hC) (fun z v => (hi z v).2) x y⟩

end DifferentialGeometry

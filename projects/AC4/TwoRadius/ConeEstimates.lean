import TwoRadius.SignedBolt
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Topology
namespace TwoRadius.Orbit
open Formula

/-- Leading differentiated conical limits in arclength gauge. A and B are the
horizontal and vertical cone slopes. The soliton normalization is Ric+Hess f=g/2. -/
structure ConicalEnd (g : Profile) (A B : ℝ) : Prop where
  short_positive : 0<B
  short_axis : B<A
  a_linear : Tendsto (fun s => g.a s/s) atTop (𝓝 A)
  b_linear : Tendsto (fun s => g.b s/s) atTop (𝓝 B)
  a_rate : Tendsto (deriv g.a) atTop (𝓝 A)
  b_rate : Tendsto (deriv g.b) atTop (𝓝 B)
  potential_quadratic : Tendsto (fun s => g.e s/s^2) atTop (𝓝 (1/4))
  potential_rate : Tendsto (fun s => g.F s/s) atTop (𝓝 (1/2))

private theorem normalized_bound {f : ℝ → ℝ} {a : ℝ} {k : ℕ}
    (h : Tendsto (fun s => f s/s^k) atTop (𝓝 a)) :
    ∀ᶠ s in atTop, |f s| ≤ s^(k+1) := by
  filter_upwards [h.abs.eventually (gt_mem_nhds (show abs a < abs a+1 by linarith)),
    eventually_ge_atTop (|a|+1),eventually_gt_atTop (0:ℝ)] with s hb ha hs
  rw [abs_div,abs_of_nonneg (pow_nonneg hs.le k)] at hb
  rw [pow_succ,mul_comm]
  exact (div_le_iff₀ (pow_pos hs _)).mp (hb.le.trans ha)

private theorem finite_growth {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) : PolynomialGrowth f := by
  refine ⟨1,?_⟩
  filter_upwards [h.abs.eventually (gt_mem_nhds (show abs a < abs a+1 by linarith)),eventually_ge_atTop (|a|+1)] with s hs ha
  simpa only [pow_one] using hs.le.trans ha

namespace ConicalEnd
variable {g : Profile} {A B : ℝ} (ac : ConicalEnd g A B)
include ac

theorem slopes : ConicalSlopes g (B/A) A := by
  have ha := ac.short_positive.trans ac.short_axis
  refine ⟨div_pos ac.short_positive ha,(div_lt_one ha).mpr ac.short_axis,ha,?_,ac.a_rate,?_,
    tendsto_id.num ha ac.a_linear, (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).num (by norm_num) ac.potential_quadratic,
    tendsto_id.num (by norm_num) ac.potential_rate⟩
  · apply (ac.b_linear.div ac.a_linear ha.ne').congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    change (g.b s/s)/(g.a s/s) = g.b s/g.a s
    rw [div_div_div_cancel_right₀ hs.ne']
  · simpa [ha.ne'] using ac.b_rate

theorem controls {n : ℕ} (b : SignedBolt g n) (o : Equations g) : EndControl g := by
  have ha := ac.short_positive.trans ac.short_axis
  have atA := tendsto_id.num ha ac.a_linear
  have atB := tendsto_id.num ac.short_positive ac.b_linear
  have ia0 := tendsto_inv_atTop_zero.comp atA
  have ib0 := tendsto_inv_atTop_zero.comp atB
  have alpha : Tendsto g.α atTop (𝓝 0) := by
    have hh := ac.a_rate.mul ia0
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [o.radius_derivative hs]
    change g.a s*g.α s*(g.a s)⁻¹ = _
    field_simp [(o.a_pos s hs).ne']
  have beta : Tendsto g.β atTop (𝓝 0) := by
    have hh := ac.b_rate.mul ib0
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [(o.radius_b s hs).deriv]
    change g.b s*g.β s*(g.b s)⁻¹ = _
    field_simp [(o.b_pos s hs).ne']
  have Plinear : Tendsto (fun s => g.P s/s) atTop (𝓝 (1/2)) := by
    have hh := ac.potential_rate.sub (((tendsto_const_nhds (x := (2:ℝ))).mul alpha).mul tendsto_inv_atTop_zero)
    have hhh := hh.sub (beta.mul tendsto_inv_atTop_zero)
    simp only [mul_zero,sub_zero] at hhh
    apply hhh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [o.drift s hs]; simp only [div_eq_mul_inv]; ring
  have aBound := normalized_bound (k := 1) (by simpa using ac.a_linear : Tendsto _ _ _)
  have bBound := normalized_bound (k := 1) (by simpa using ac.b_linear : Tendsto _ _ _)
  constructor
  · intro i hi
    cases i with
    | a => exact ⟨2,aBound⟩
    | b => exact ⟨2,bBound⟩
    | α => exact finite_growth alpha
    | β => exact finite_growth beta
    | ia => exact finite_growth ia0
    | ib => exact finite_growth ib0
    | w => exact (hi rfl).elim
    | e => exact ⟨3,normalized_bound ac.potential_quadratic⟩
    | F => change PolynomialGrowth g.F; exact ⟨2,normalized_bound (k := 1) (by simpa using ac.potential_rate)⟩
    | P => change PolynomialGrowth g.P; exact ⟨2,normalized_bound (k := 1) (by simpa using Plinear)⟩
  · obtain ⟨m,hm,mw⟩ := b.radial_weight
    filter_upwards [aBound,bBound,eventually_ge_atTop m,eventually_gt_atTop (16:ℝ),
      ac.potential_quadratic.eventually (lt_mem_nhds (show (1:ℝ)/8<1/4 by norm_num)),
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with s aB bB hms hs he hexp
    have hs0 : 0<s := by linarith
    rw [abs_of_pos (o.a_pos s hs0)] at aB
    rw [abs_of_pos (o.b_pos s hs0)] at bB
    rw [abs_of_pos (o.w_pos s hs0),mw]
    have he' : 2*s ≤ g.e s := by
      have hh := (lt_div_iff₀ (sq_pos_of_pos hs0)).mp he
      nlinarith only [hh,mul_pos hs0 (sub_pos.mpr hs)]
    have hapos := (o.a_pos s hs0).le
    have hbpos := (o.b_pos s hs0).le
    have pol : m*g.a s^2*g.b s ≤ s^7 := by
      calc
        _ ≤ s*(s^2)^2*(s^2) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ s^7 * Real.exp (-s + -s) :=
        mul_le_mul pol (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (pow_nonneg hs0.le _)
      _ = (s^7*Real.exp (-s))*Real.exp (-s) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hexp.le

end ConicalEnd
end TwoRadius.Orbit

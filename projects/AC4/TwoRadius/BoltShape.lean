import TwoRadius.TestJets
import TwoRadius.UpperRatio

open Set Filter Topology
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula

private noncomputable abbrev testPoly (γ : ℝ) := const γ*(1-x)-u

private theorem test_equation {g : Profile} (o : Equations g) {s : ℝ} (hs : 0<s) {γ : ℝ}
    (hg : γ=1 ∨ γ=2) :
    (g.a s)^2*(deriv (deriv (g.test γ)) s-(g.P s+2*g.β s)*deriv (g.test γ) s) =
    2*((deriv g.a s-γ*g.value Q s)^2+(3-γ)^2*(g.value Q s)^2)*g.test γ s -
    2*γ*(1-g.value x s)*(deriv g.a s+(3-2*γ)*g.value Q s)^2 := by
  have agree : g.test γ =ᶠ[𝓝 s] g.value (testPoly γ) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    unfold Profile.test
    rw [o.regU_eq ht]
    change _ = γ*(((1:ℕ):ℝ)-g.value x t)-g.value u t
    simp only [Nat.cast_one]
  rw [agree.deriv.deriv_eq,agree.deriv_eq,agree.eq_of_nhds,
    (o.eventually_deriv hs _).deriv_eq,(o.hasDerivAt _ hs).deriv,(o.hasDerivAt _ hs).deriv,o.radius_derivative hs]
  rcases hg with rfl | rfl <;> unfold testPoly <;> orbit_simp <;>
    field_simp [(o.a_pos s hs).ne'] <;> ring

namespace SmoothBolt
variable {g : Profile} {B C : ℝ → ℝ} {n : ℕ} {r v : ℝ}
    (b : SmoothBolt g B C n) (o : Equations g) (ac : ConicalSlopes g r v) (bounds : EndControl g)
include b o ac bounds

private theorem test_lower {γ : ℝ} (hg : γ=1 ∨ γ=2) {t : ℝ} (ht : 0≤t) :
    min 0 (γ-n) ≤ g.test γ t := by
  rw [← b.test_zero γ]
  have hp : 0 < γ := by rcases hg with rfl | rfl <;> norm_num
  have hu : Tendsto g.regU atTop (𝓝 0) := by
    change Tendsto (fun t => deriv g.b t-g.value Q t*deriv g.a t) atTop (𝓝 0)
    simpa only [sub_self] using ac.vertical_limit.sub (ac.ratio_limit.mul ac.horizontal_limit)
  have hx : Tendsto (g.value x) atTop (𝓝 (r*r)) := ac.ratio_limit.mul ac.ratio_limit
  have hlim : Tendsto (g.test γ) atTop (𝓝 (γ*(1-r*r)-0)) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hx)).sub hu
  have hr : 0 < γ*(1-r*r)-0 := by rw [sub_zero]; apply mul_pos hp; nlinarith [mul_pos (sub_pos.mpr ac.short_axis) (show 0 < 1+r by linarith [ac.ratio_positive])]
  apply lower_from_bolt (b.smooth_test γ).continuous (hlim.eventually (lt_mem_nhds hr)) _ ht
  intro s hs hneg hm
  have eqn := test_equation o hs hg
  rw [hm.deriv_eq_zero,mul_zero,sub_zero] at eqn
  have hQ : 0 < g.value Q s := by rw [value_Q]; exact div_pos (o.b_pos s hs) (o.a_pos s hs)
  have h3 : 0 < 3-γ := by rcases hg with rfl|rfl <;> norm_num
  have coeff : 0 < (deriv g.a s-γ*g.value Q s)^2+(3-γ)^2*(g.value Q s)^2 := by positivity
  have neg := mul_neg_of_pos_of_neg (show 0 < 2*((deriv g.a s-γ*g.value Q s)^2+(3-γ)^2*(g.value Q s)^2) by linarith) hneg
  have hh := sub_pos.mpr (b.axis_order o ac bounds hs).1
  have rhs := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2*γ) hh.le)
    (sq_nonneg (deriv g.a s+(3-2*γ)*g.value Q s))
  have hdd := neg_of_mul_neg_right (show (g.a s)^2 * deriv (deriv (g.test γ)) s < 0 by linarith only [eqn,neg,rhs])
    (sq_nonneg _)
  have drop := right_drop (b.smooth_test γ).continuous.continuousAt hm.deriv_eq_zero hdd
  obtain ⟨j,hj,hj'⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and drop).exists
  exact hj'.not_ge hj

/-- The weight and shape proposition, initially stated with the sign of the
potential Hessian explicit. The radial potential comparison supplies this sign. -/
theorem weight_and_shape (hF : 0 < deriv g.F 0) :
    n = 1 ∧ (∀ s, 0<s → g.value u s ≤ 1-g.value x s) ∧
    4 ≤ g.value D 0 ∧ g.value D 0 ≤ 6/(deriv g.F 0+1/2) := by
  have hD : 0 < g.a 0^2 := sq_pos_of_pos (b.a_positive 0)
  have hn1 : n = 1 := by
    by_contra hne
    have hn0 := b.n_pos
    have hnat : 0<n := by exact_mod_cast hn0
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2≤n)
    have jets := b.test_jets o 2
    have coef : (8-2*(2:ℝ)*n)/g.a 0^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
    have dd : deriv (deriv (g.test 2)) 0 < 0 := by rw [jets.2]; exact mul_neg_of_pos_of_neg hn0 (by linarith)
    obtain ⟨t,ht,hd⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin).and (right_drop (b.smooth_test 2).continuous.continuousAt jets.1 dd)).exists
    have low := b.test_lower o ac bounds (γ := 2) (Or.inr rfl) (le_of_lt ht)
    rw [b.test_zero] at hd
    rw [min_eq_right (by linarith)] at low
    exact hd.not_ge low
  have hnon {s : ℝ} (hs : 0≤s) : 0 ≤ g.test 1 s := by
    simpa [hn1] using b.test_lower o ac bounds (γ := 1) (Or.inl rfl) hs
  refine ⟨hn1,fun s hs => ?_,?_,?_⟩
  · have hi := hnon hs.le
    change 0 ≤ 1*(1-g.value x s)-g.regU s at hi
    rw [o.regU_eq hs] at hi; linarith
  · have hz : g.regZ B C 0 ≤ 1 := le_of_tendsto
      (b.smooth_Z.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (show ∀ᶠ t in 𝓝[>] 0, g.regZ B C t ≤ 1 from eventually_nhdsWithin_of_forall fun _ ht => b.upper_ratio o ac bounds ht)
    rw [b.ratio_at_bolt o,hn1] at hz; norm_num at hz; linarith
  · have jets := b.test_jets o 1
    have dd : 0 ≤ deriv (deriv (g.test 1)) 0 := by
      by_contra! hn
      obtain ⟨t,ht,hlt⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin).and (right_drop (b.smooth_test 1).continuous.continuousAt jets.1 hn)).exists
      have hz := b.test_zero 1
      rw [hn1] at hz; norm_num at hz
      linarith [hnon (le_of_lt ht)]
    rw [jets.2,hn1] at dd
    norm_num at dd
    rw [Equations.value_D,le_div_iff₀ (by linarith)]
    have hi : deriv g.F 0+1/2 ≤ 6/g.a 0^2 := by linarith
    linarith [(le_div_iff₀ hD).mp hi]

end SmoothBolt
end TwoRadius.Orbit

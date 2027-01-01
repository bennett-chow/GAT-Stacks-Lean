import TwoRadius.Boundary
import Mathlib.Analysis.SpecialFunctions.Exp

open Filter Topology
namespace TwoRadius.Orbit
open Formula

/-- Eventual polynomial growth in the arclength coordinate. The multiplicative
constant can be absorbed by increasing the natural exponent. -/
def PolynomialGrowth (v : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∀ᶠ s in atTop, |v s| ≤ s^n

/-- The differentiated conical estimates give polynomial growth of the orbit
coordinates. The radial weight of a shrinker with Gaussian decay eventually
satisfies the weaker exponential bound used here. -/
structure EndControl (g : Profile) : Prop where
  coordinates : ∀ i : Coord, i ≠ .w → PolynomialGrowth (fun s => g.state s i)
  decay : ∀ᶠ s in atTop, |g.w s| ≤ Real.exp (-s)

namespace EndControl
variable {g : Profile} (bnd : EndControl g)
include bnd

/-- Every polynomial formula and each of its orbit derivatives has polynomial growth. -/
theorem growth (j : Formula) : PolynomialGrowth (g.value j) := by
  induction j with
  | var i =>
    by_cases hi : i = .w
    · subst i
      refine ⟨0,?_⟩
      filter_upwards [bnd.decay,eventually_ge_atTop (0 : ℝ)] with s hw hs
      exact (pow_zero s).symm ▸ hw.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
    · exact bnd.coordinates i hi
  | const r =>
    refine ⟨1,?_⟩
    change ∀ᶠ s : ℝ in atTop, |r| ≤ s^1
    simpa only [pow_one] using eventually_ge_atTop |r|
  | neg j hj =>
    obtain ⟨n,hn⟩ := hj
    refine ⟨n,?_⟩
    filter_upwards [hn] with s hs
    change |-(g.value j s)| ≤ _
    simpa only [abs_neg] using hs
  | add j k hj hk =>
    obtain ⟨n,hn⟩ := hj
    obtain ⟨m,hm⟩ := hk
    refine ⟨max n m + 1,?_⟩
    filter_upwards [hn,hm,eventually_ge_atTop (2 : ℝ)] with s hn hm hs
    have h1 : 1 ≤ s := by linarith
    have hmax := pow_nonneg (show 0 ≤ s by linarith) (max n m)
    change |g.value j s+g.value k s| ≤ _
    calc
      _ ≤ |g.value j s|+|g.value k s| := abs_add_le ..
      _ ≤ s^(max n m) + s^(max n m) :=
        add_le_add (hn.trans (pow_le_pow_right₀ h1 (le_max_left ..)))
          (hm.trans (pow_le_pow_right₀ h1 (le_max_right ..)))
      _ ≤ s^(max n m + 1) := by rw [pow_succ]; nlinarith [mul_nonneg hmax (sub_nonneg.mpr hs)]
  | mul j k hj hk =>
    obtain ⟨n,hn⟩ := hj
    obtain ⟨m,hm⟩ := hk
    refine ⟨n+m,?_⟩
    filter_upwards [hn,hm,eventually_ge_atTop (0 : ℝ)] with s hn hm hs
    change |g.value j s*g.value k s| ≤ _
    rw [abs_mul,pow_add]
    exact mul_le_mul hn hm (abs_nonneg _) (pow_nonneg hs _)

theorem weighted_limit (j : Formula) :
    Tendsto (fun s => g.w s*g.value j s) atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := bnd.growth j
  apply squeeze_zero_norm' _ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  filter_upwards [hn,bnd.decay,eventually_ge_atTop (0 : ℝ)] with s hj hw hs
  rw [Real.norm_eq_abs, abs_mul, mul_comm (s^n)]
  exact mul_le_mul hw hj (abs_nonneg _) (Real.exp_pos _).le

/-- Each Wronskian is w times a polynomial in the orbit state on the open end.
The regular extension Z is used only through agreement at positive radii. -/
theorem fluxLimits (o : Equations g) {Z : ℝ → ℝ}
    (hZ : ∀ s, 0 < s → Z s = g.value z s) : FluxLimits g Z := by
  have simple (y : Formula) : Tendsto (wronskian g.w g.e (g.value y)) atTop (𝓝 0) := by
    apply (bnd.weighted_limit (e*y.dot-y*e.dot)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    unfold wronskian
    rw [(o.hasDerivAt y hs).deriv,(o.potential s hs).deriv]
    change g.w s*(g.e s*g.value y.dot s-g.value y s*g.F s) = _
    ring
  have agree {s : ℝ} (hs : 0 < s) : nodal Z =ᶠ[𝓝 s] g.value q := by
    filter_upwards [lt_mem_nhds hs] with t ht
    change Z t+1 = g.value z t + ((1 : ℕ) : ℝ)
    simp only [hZ t ht, Nat.cast_one]
  refine ⟨simple y₄,simple yH,bnd.weighted_limit (α+β),?_,?_⟩
  · apply (bnd.weighted_limit (Formula.sq c*(p*q.dot-q*p.dot))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    unfold wronskian
    rw [(agree hs).eq_of_nhds,(agree hs).deriv_eq,(o.hasDerivAt q hs).deriv,(o.hasDerivAt p hs).deriv]
    change g.w s*(g.value (Formula.sq c) s*(g.value p s*g.value q.dot s-g.value q s*g.value p.dot s)) =
      g.value p s*(g.w s*g.value (Formula.sq c) s*g.value q.dot s)-
      g.value q s*(g.w s*g.value (Formula.sq c) s*g.value p.dot s)
    ring
  · apply (bnd.weighted_limit (Formula.sq c*q.dot)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [(agree hs).deriv_eq,(o.hasDerivAt q hs).deriv]
    change g.w s*(g.value (Formula.sq c) s*g.value q.dot s) = _
    exact (mul_assoc ..).symm

end EndControl
end TwoRadius.Orbit

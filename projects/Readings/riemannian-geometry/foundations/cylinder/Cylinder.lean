import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linter.Lint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Lines on closed flat surfaces

Reciprocal curvature along a ruling and a test for constancy of its
direction. The second calculation only assumes the projected lines
have no bounded transverse intersections locally.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace FlatCylinder

section Ruling

theorem inverse_second {f : ℝ → ℝ} {t x y : ℝ}
    (h : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ f u)
    (hp : f t ≠ 0) (hx : HasDerivAt f x t) (hy : HasDerivAt (deriv f) y t) :
    deriv (deriv (fun u => (f u)⁻¹)) t =
      (2*x^2 - f t*y) / (f t)^3 := by
  have e : deriv (fun u => (f u)⁻¹) =ᶠ[𝓝 t] fun u => -deriv f u / (f u)^2 := by
    filter_upwards [h, hx.continuousAt.eventually_ne hp] with u hd hn
    exact (hd.hasDerivAt.inv hn).deriv
  rw [e.deriv_eq]
  change deriv (-deriv f / f ^ 2) t = _
  rw [(hy.neg.div (hx.pow 2) (pow_ne_zero _ hp)).deriv]
  simp only [Pi.neg_apply, Pi.pow_apply, hx.deriv]
  norm_num
  field_simp
  ring

theorem reciprocal {f : ℝ → ℝ} {t x y : ℝ}
    (h : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ f u)
    (hp : f t ≠ 0) (hx : HasDerivAt f x t) (hy : HasDerivAt (deriv f) y t)
    (he : f t*y = 2*x^2) :
    deriv (deriv (fun u => (f u)⁻¹)) t = 0 := by
  rw [inverse_second h hp hx hy, he, sub_self, zero_div]

theorem affine {g : ℝ → ℝ} {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    (hg : DifferentiableOn ℝ g I) (hd : DifferentiableOn ℝ (deriv g) I)
    (hz : ∀ t ∈ I, deriv (deriv g) t = 0) :
    ∃ a b : ℝ, ∀ t ∈ I, g t = a*t+b := by
  obtain ⟨a,ha⟩ := ho.exists_is_const_of_deriv_eq_zero hc hd (fun t ht => hz t ht)
  have dc (t : ℝ) : HasDerivAt (fun s : ℝ => a*s) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  have ds : DifferentiableOn ℝ (fun t : ℝ => g t - a*t) I :=
    hg.sub (fun t _ => (dc t).differentiableAt.differentiableWithinAt)
  obtain ⟨b,hb⟩ := ho.exists_is_const_of_deriv_eq_zero hc ds (by
    intro t ht
    have dg := (hg.differentiableAt (ho.mem_nhds ht)).hasDerivAt
    change deriv (g - fun u : ℝ => a*u) t = 0
    rw [(dg.sub (dc t)).deriv, ha t ht, sub_self])
  exact ⟨a,b,fun t ht => by linarith [hb t ht]⟩

theorem endpoint {a b t : ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (ht : t ∈ closure I) (hf : ContinuousWithinAt f I t)
    (he : ∀ s ∈ I, (a*s+b)*f s = 1) :
    (a*t+b)*f t = 1 := by
  have hc : ContinuousWithinAt (fun s => (a*s+b)*f s) I t :=
    ((continuousWithinAt_const.mul continuousWithinAt_id).add continuousWithinAt_const).mul hf
  have hn : NeBot (𝓝[I] t) := mem_closure_iff_nhdsWithin_neBot.mp ht
  exact tendsto_nhds_unique hc ((tendsto_const_nhds (x := (1 : ℝ))).congr'
    (eventually_mem_nhdsWithin.mono fun s hs => (he s hs).symm))

theorem regular_end {a b t u : ℝ} (h : (a*t+b)*u = 1) : a*t+b ≠ 0 ∧ u ≠ 0 :=
  ⟨left_ne_zero_of_mul_eq_one h, right_ne_zero_of_mul_eq_one h⟩

theorem complete {a b : ℝ} {f : ℝ → ℝ} (he : ∀ s, (a*s+b)*f s = 1) :
    a = 0 ∧ ∀ s, f s = f 0 := by
  have ha : a = 0 := by
    by_contra hn
    have bad := he (-b/a)
    rw [mul_div_cancel₀ _ hn, neg_add_cancel, zero_mul] at bad
    exact zero_ne_one bad
  subst a
  have h : ∀ s, b*f s = 1 := by simpa using he
  exact ⟨rfl, fun s => mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (h 0))
    ((h s).trans (h 0).symm)⟩

end Ruling


section Direction

theorem intersection {b m R : ℝ}
    (h : ∀ t : ℝ, |t| ≤ R → b + t*m = 0 → m = 0) :
    R*|m| ≤ |b| := by
  by_cases hz : m = 0
  · simp [hz]
  by_contra! e
  have hq : |(-b)/m| ≤ R := by
    rw [abs_div, abs_neg]
    exact ((div_lt_iff₀ (abs_pos.mpr hz)).mpr e).le
  exact hz (h _ hq (by rw [div_mul_cancel₀ _ hz, add_neg_cancel]))

theorem small_slope {m b : ℝ → ℝ} {C : ℝ} (hc : 0 < C) (hm : m 0 = 0)
    (hb : ∀ᶠ s in 𝓝 (0 : ℝ), |b s| ≤ C * |s|)
    (h : ∀ R : ℝ, 0 < R → ∀ᶠ s in 𝓝 (0 : ℝ),
      ∀ t : ℝ, |t| ≤ R → b s + t*m s = 0 → m s = 0) :
    HasDerivAt m 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  let R := 2*C/ε
  have hr : 0 < R := by unfold R; positivity
  have he : R*ε = 2*C := div_mul_cancel₀ _ hε.ne'
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,
    (h R hr).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hi hn
  have hp : 0 < |s| := abs_pos.mpr hn
  have hh := (intersection hi).trans hs
  rw [Real.dist_eq, sub_zero, zero_add, hm, sub_zero, smul_eq_mul, abs_mul, abs_inv,
    inv_mul_lt_iff₀ hp]
  apply lt_of_mul_lt_mul_left _ hr.le
  calc
    _ ≤ C*|s| := hh
    _ < 2*C*|s| := mul_lt_mul_of_pos_right (by linarith) hp
    _ = R*(|s| * ε) := by rw [← he]; ring

theorem other_slope {m n a b c : ℝ → ℝ} {u v : ℝ}
    (hm : HasDerivAt m 0 0) (ha : HasDerivAt a 0 0)
    (hb : HasDerivAt b u 0) (hc : HasDerivAt c v 0) (hz : c 0 ≠ 0)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), a s + m s * b s + n s * c s = 0)
    (ha0 : a 0 = 0) (hm0 : m 0 = 0) : HasDerivAt n 0 0 := by
  have ef : n =ᶠ[𝓝 0] fun s => -(a s + m s * b s) / c s := by
    filter_upwards [he, hc.continuousAt.eventually_ne hz] with s hs hd
    rw [eq_div_iff hd]
    linarith
  have hd := ((ha.add (hm.mul hb)).neg.div hc hz).congr_of_eventuallyEq ef
  simpa [hm0, ha0] using hd

theorem normalize {x y : ℝ → ℝ} (hx : HasDerivAt x 0 0) (hy : HasDerivAt y 0 0) :
    HasDerivAt (fun s => 1 + x s * x s + y s * y s) 0 0 := by
  simpa using! (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hx.mul hx)).add (hy.mul hy))

theorem projector {x y : ℝ → ℝ} (hx : HasDerivAt x 0 0) (hy : HasDerivAt y 0 0)
    (a b c : ℝ) :
    HasDerivAt (fun s => (a + b*x s + c*y s)^2 / (1 + x s*x s + y s*y s)) 0 0 := by
  have hp : 0 < 1 + x 0*x 0 + y 0*y 0 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (y 0)]
  have hn := (((hasDerivAt_const (0 : ℝ) a).add (hx.const_mul b)).add (hy.const_mul c)).pow 2
  simpa using! hn.div (normalize hx hy) hp.ne'

theorem along_interval {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    {f : ℝ → ℝ} (hf : ∀ t ∈ I, HasDerivAt f 0 t) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) : f a = f b :=
  ho.is_const_of_deriv_eq_zero hc (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ht).deriv) ha hb

end Direction

end FlatCylinder

import TwoRadius.BoltJets

open Set Filter Topology
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula

/-- Two derivatives at a prescribed point, with enough neighborhood regularity
to apply the product rule twice. -/
private structure Jet (f : ℝ → ℝ) (x v d dd : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  value : f x = v
  first : deriv f x = d
  second : deriv (deriv f) x = dd

private theorem Jet.ofSmooth {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (s : ℝ) :
    Jet f s (f s) (deriv f s) (deriv (deriv f) s) := ⟨h,rfl,rfl,rfl⟩
private theorem Jet.constant (v s : ℝ) : Jet (fun _ => v) s v 0 0 :=
  ⟨contDiff_const,rfl,by simp,by simp⟩

private theorem Jet.mul {f g : ℝ → ℝ} {s v d dd u k kk : ℝ}
    (a : Jet f s v d dd) (b : Jet g s u k kk) :
    Jet (fun t => f t*g t) s (v*u) (d*u+v*k) (dd*u+2*d*k+v*kk) := by
  have df := a.smooth.differentiable (by simp)
  have dg := b.smooth.differentiable (by simp)
  have df' := (contDiff_infty_iff_deriv.mp a.smooth).2.differentiable (by simp)
  have dg' := (contDiff_infty_iff_deriv.mp b.smooth).2.differentiable (by simp)
  have h1 : deriv (fun t => f t*g t) = fun t => deriv f t*g t+f t*deriv g t :=
    funext fun t => ((df t).hasDerivAt.mul (dg t).hasDerivAt).deriv
  refine ⟨a.smooth.mul b.smooth,by rw [a.value,b.value],?_,?_⟩
  · rw [h1]; simp [a.first,b.first,a.value,b.value]
  · rw [h1,show deriv (fun t => deriv f t*g t+f t*deriv g t) s = _ from
      (((df' s).hasDerivAt.mul (dg s).hasDerivAt).add ((df s).hasDerivAt.mul (dg' s).hasDerivAt)).deriv]
    rw [a.second,b.second,a.first,b.first,a.value,b.value]; ring

private theorem Jet.sub {f g : ℝ → ℝ} {s v d dd u k kk : ℝ}
    (a : Jet f s v d dd) (b : Jet g s u k kk) :
    Jet (fun t => f t-g t) s (v-u) (d-k) (dd-kk) := by
  have df := a.smooth.differentiable (by simp)
  have dg := b.smooth.differentiable (by simp)
  have df' := (contDiff_infty_iff_deriv.mp a.smooth).2.differentiable (by simp)
  have dg' := (contDiff_infty_iff_deriv.mp b.smooth).2.differentiable (by simp)
  have h1 : deriv (fun t => f t-g t) = fun t => deriv f t-deriv g t :=
    funext fun t => ((df t).hasDerivAt.sub (dg t).hasDerivAt).deriv
  refine ⟨a.smooth.sub b.smooth,by rw [a.value,b.value],?_,?_⟩
  · rw [h1]; simp [a.first,b.first]
  · rw [h1,show deriv (fun t => deriv f t-deriv g t) s = _ from
      ((df' s).hasDerivAt.sub (dg' s).hasDerivAt).deriv,a.second,b.second]

namespace SmoothBolt
variable {g : Profile} {B C : ℝ → ℝ} {n : ℕ} (b : SmoothBolt g B C n) (o : Equations g)
include b o

/-- Taylor data of the two shape tests, derived without imposing a Taylor
coefficient on either test or imposing a value for the normal weight. -/
theorem test_jets (γ : ℝ) : deriv (g.test γ) 0 = 0 ∧
    deriv (deriv (g.test γ)) 0 =
    n*(-deriv g.F 0-1/2+(8-2*γ*n)/g.a 0^2) := by
  have Qj := Jet.ofSmooth b.smooth_Q 0
  have bj := Jet.ofSmooth (contDiff_infty_iff_deriv.mp b.smooth_b).2 0
  have aj := Jet.ofSmooth (contDiff_infty_iff_deriv.mp b.a_smooth).2 0
  have j := ((Jet.constant γ 0).mul ((Jet.constant 1 0).sub (Qj.mul Qj))).sub (bj.sub (Qj.mul aj))
  have dq : deriv (g.value Q) 0 = n/g.a 0 := by
    rw [show deriv (g.value Q) 0 = _ from
      (((b.smooth_b.differentiable (by simp)) 0).hasDerivAt.div
        (((b.a_smooth.differentiable (by simp)) 0).hasDerivAt) (b.a_positive 0).ne').deriv]
    rw [b.b'_zero,b.b_zero]; field_simp [(b.a_positive 0).ne']; ring
  constructor
  · convert j.first using 1 <;> try rfl
    rw [b.Q_zero,b.a'_zero,b.vertical_second o]; ring
  · convert j.second using 1 <;> try rfl
    rw [b.Q_zero,b.a'_zero,b.vertical_third o,b.horizontal_jet o,dq]
    field_simp [(b.a_positive 0).ne']; ring

theorem ratio_at_bolt : g.regZ B C 0 = (2-g.value D 0/4)/n := by
  unfold Profile.regZ
  rw [← b.a''_zero,b.horizontal_jet o,b.circle_weight,Equations.value_D]
  field_simp [(b.a_positive 0).ne',b.n_pos.ne']

end SmoothBolt
end TwoRadius.Orbit

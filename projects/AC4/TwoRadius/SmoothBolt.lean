import TwoRadius.End

open Set Filter Topology
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula

/-- Smooth radial data in signed arclength. B and C are the smooth factors in
b=sB and a'=sC. Their values and derivatives, apart from the integer weight
B(0), are free. The overall normalization of the integrating factor is arbitrary. -/
structure SmoothBolt (g : Profile) (B C : ℝ → ℝ) (n : ℕ) : Prop where
  a_smooth : ContDiff ℝ ∞ g.a
  e_smooth : ContDiff ℝ ∞ g.e
  B_smooth : ContDiff ℝ ∞ B
  C_smooth : ContDiff ℝ ∞ C
  a_positive : ∀ s, 0 < g.a s
  B_positive : ∀ s, 0 < B s
  b_factor : ∀ s, g.b s = s * B s
  a_factor : ∀ s, deriv g.a s = s * C s
  potential_rate : g.F = deriv g.e
  potential_zero : g.F 0 = 0
  circle_weight : B 0 = n
  radial_weight : ∃ m : ℝ, 0 < m ∧ ∀ s, g.w s = m*g.a s^2*g.b s*Real.exp (-g.e s)

/-- Differentiated AC data for the biaxial branch with short vertical axis.
Here r is the limiting angular length ratio B/A and v the horizontal slope. -/
structure ConicalSlopes (g : Profile) (r v : ℝ) : Prop where
  ratio_positive : 0 < r
  short_axis : r < 1
  slope_positive : 0 < v
  ratio_limit : Tendsto (g.value Q) atTop (𝓝 r)
  horizontal_limit : Tendsto (deriv g.a) atTop (𝓝 v)
  vertical_limit : Tendsto (deriv g.b) atTop (𝓝 (r*v))
  radius_escape : Tendsto g.a atTop atTop
  potential_escape : Tendsto g.e atTop atTop
  speed_escape : Tendsto g.F atTop atTop

noncomputable def Profile.regU (g : Profile) (s : ℝ) := deriv g.b s - g.value Q s * deriv g.a s
noncomputable def Profile.test (g : Profile) (γ s : ℝ) := γ*(1-g.value x s)-g.regU s
noncomputable def Profile.regZ (g : Profile) (B C : ℝ → ℝ) (s : ℝ) := g.a s*C s/B s

namespace SmoothBolt
variable {g : Profile} {B C : ℝ → ℝ} {n : ℕ} (b : SmoothBolt g B C n)
include b

theorem smooth_b : ContDiff ℝ ∞ g.b := by
  rw [show g.b = fun s => s*B s from funext b.b_factor]
  exact contDiff_id.mul b.B_smooth

theorem smooth_F : ContDiff ℝ ∞ g.F := by
  rw [b.potential_rate]; exact (contDiff_infty_iff_deriv.mp b.e_smooth).2

theorem smooth_Q : ContDiff ℝ ∞ (g.value Q) := by
  change ContDiff ℝ ∞ (fun s => g.b s * (g.a s)⁻¹)
  exact b.smooth_b.mul (b.a_smooth.inv (fun t => (b.a_positive t).ne'))

theorem smooth_x : ContDiff ℝ ∞ (g.value x) := b.smooth_Q.mul b.smooth_Q
theorem smooth_D : ContDiff ℝ ∞ (g.value D) := b.a_smooth.mul b.a_smooth
theorem smooth_Z : ContDiff ℝ ∞ (g.regZ B C) := (b.a_smooth.mul b.C_smooth).div b.B_smooth
  (fun t => (b.B_positive t).ne')
theorem smooth_U : ContDiff ℝ ∞ g.regU :=
  (contDiff_infty_iff_deriv.mp b.smooth_b).2.sub (b.smooth_Q.mul (contDiff_infty_iff_deriv.mp b.a_smooth).2)
theorem smooth_test (γ : ℝ) : ContDiff ℝ ∞ (g.test γ) :=
  (contDiff_const.mul (contDiff_const.sub b.smooth_x)).sub b.smooth_U

theorem b_zero : g.b 0 = 0 := by rw [b.b_factor]; simp
theorem a'_zero : deriv g.a 0 = 0 := by rw [b.a_factor]; simp
theorem b'_zero : deriv g.b 0 = n := by
  rw [show g.b = fun s => s*B s from funext b.b_factor]
  change deriv (id * B) 0 = _
  rw [((hasDerivAt_id (0:ℝ)).mul ((b.B_smooth.differentiable (by simp)) 0).hasDerivAt).deriv]
  simpa using b.circle_weight
theorem a''_zero : deriv (deriv g.a) 0 = C 0 := by
  rw [show deriv g.a = fun s => s*C s from funext b.a_factor]
  change deriv (id * C) 0 = _
  simpa using ((hasDerivAt_id (0:ℝ)).mul ((b.C_smooth.differentiable (by simp)) 0).hasDerivAt).deriv
theorem n_pos : 0 < (n : ℝ) := b.circle_weight ▸ b.B_positive 0
theorem Q_zero : g.value Q 0 = 0 := by change g.b 0*(g.a 0)⁻¹ = 0; rw [b.b_zero,zero_mul]
theorem test_zero (γ : ℝ) : g.test γ 0 = γ-n := by
  change γ*(1-g.value Q 0*g.value Q 0)-(deriv g.b 0-g.value Q 0*deriv g.a 0) = _
  rw [b.Q_zero,b.b'_zero]; ring

theorem w_cont : Continuous g.w := by
  obtain ⟨m,_,hm⟩ := b.radial_weight
  rw [funext hm]
  have := b.a_smooth.continuous
  have := b.smooth_b.continuous
  have := b.e_smooth.continuous
  fun_prop
theorem w_zero : g.w 0 = 0 := by obtain ⟨_,_,hm⟩ := b.radial_weight; simp [hm,b.b_zero]

theorem Z_interior (o : Equations g) {s : ℝ} (hs : 0 < s) : g.regZ B C s = g.value z s := by
  have he := o.radius_derivative hs
  rw [b.a_factor] at he
  change g.a s * C s / B s = g.α s * (g.a s*g.a s)*(g.b s)⁻¹
  rw [b.b_factor]; field_simp [hs.ne',(b.B_positive s).ne']; nlinarith [congrArg (g.a s * ·) he]

end SmoothBolt

theorem Equations.regU_eq {g : Profile} (o : Equations g) {s : ℝ} (hs : 0 < s) :
    g.regU s = g.value u s := by
  unfold Profile.regU
  rw [(o.radius_b s hs).deriv,o.radius_derivative hs]
  orbit_simp
  field_simp [(o.a_pos s hs).ne']

theorem value_Q {g : Profile} {s : ℝ} : g.value Q s = g.b s/g.a s := by rfl

end TwoRadius.Orbit

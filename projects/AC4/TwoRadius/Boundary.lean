import TwoRadius.Identities
import TwoRadius.HalfLine
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Topology

namespace TwoRadius.Orbit
open Formula

/-- The regular extension of the nodal unknown z+1 to the bolt. Lean's totalized
division at zero would give the wrong value if the interior formula were used there. -/
noncomputable def nodal (Z : ℝ → ℝ) (s : ℝ) := Z s + 1

/-- Data used from the earlier sections of the paper and from the smooth bolt and
differentiated AC end. Functions marked C¹ have regular extensions across zero.
All inequalities for the orbit variables concern the principal interval. -/
structure SectionInputs (g : Profile) (Z : ℝ → ℝ) : Prop where
  regular_D : ContDiff ℝ 1 (g.value D)
  regular_x : ContDiff ℝ 1 (g.value x)
  regular_z : ContDiff ℝ 1 Z
  regular_e : ContDiff ℝ 1 g.e
  regular_w : ContinuousOn g.w (Ici 0)
  interior_z : ∀ s, 0 < s → Z s = g.value z s
  bolt_b : g.b 0 = 0
  bolt_w : g.w 0 = 0
  bolt_size : 4 ≤ g.value D 0 ∧ g.value D 0 < 12
  bolt_z : Z 0 = 2 - g.value D 0 / 4
  bolt_e : g.e 0 < 0
  increasing_potential : ∀ s, 0 < s → 0 < g.F s
  upper_x : ∀ s, 0 < s → g.value x s < 1
  shape : ∀ s, 0 < s → 0 < g.value u s ∧ g.value u s ≤ 1-g.value x s
  upper_z : ∀ s, 0 < s → Z s ≤ 1
  end_D : Tendsto (g.value D) atTop atTop
  end_e : Tendsto g.e atTop atTop
  end_z : ∀ᶠ s in atTop, 0 < Z s

/-- Endpoint fluxes used by the signed comparisons and the final rigidity step. -/
structure FluxLimits (g : Profile) (Z : ℝ → ℝ) : Prop where
  end_first : Tendsto (wronskian g.w g.e (g.value y₄)) atTop (𝓝 0)
  end_second : Tendsto (wronskian g.w g.e (g.value yH)) atTop (𝓝 0)
  end_sum : Tendsto (g.value sumFlux) atTop (𝓝 0)
  end_comparison : Tendsto (wronskian (g.value ell) (g.value p) (nodal Z)) atTop (𝓝 0)
  end_nodal : Tendsto (fun s => g.value ell s * deriv (nodal Z) s) atTop (𝓝 0)

/-- Section 5 comparison data with the endpoint fluxes made explicit. -/
structure BoundaryData (g : Profile) (Z : ℝ → ℝ) : Prop extends SectionInputs g Z, FluxLimits g Z

namespace BoundaryData
variable {g : Profile} {Z : ℝ → ℝ} (h : BoundaryData g Z) (o : Equations g)

include h

theorem regular_nodal : ContDiff ℝ 1 (nodal Z) := h.regular_z.add contDiff_const

theorem regular_first : ContDiff ℝ 1 (g.value y₄) := h.regular_D.sub contDiff_const

theorem regular_second : ContDiff ℝ 1 (g.value yH) := by
  have hh : g.value yH = fun s => g.value D s - barrier (g.value x s) :=
    funext fun _ => Equations.value_yH
  rw [hh]
  unfold barrier
  have := h.regular_x
  have := h.regular_D
  fun_prop

theorem continuous_barrierFlux {y : ℝ → ℝ} (hy : ContDiff ℝ 1 y) :
    ContinuousOn (wronskian g.w g.e y) (Ici 0) :=
  (h.regular_e.continuous.continuousOn.mul
    (h.regular_w.mul hy.continuous_deriv_one.continuousOn)).sub
    (hy.continuous.continuousOn.mul
    (h.regular_w.mul h.regular_e.continuous_deriv_one.continuousOn))

theorem zero_barrierFlux (y : ℝ → ℝ) : wronskian g.w g.e y 0 = 0 := by simp [wronskian,h.bolt_w]

omit h in
include o in
theorem x_pos {s : ℝ} (hs : 0 < s) : 0 < g.value x s := by
  rw [Equations.value_x]
  exact sq_pos_of_pos (div_pos (o.b_pos s hs) (o.a_pos s hs))

theorem x_zero : g.value x 0 = 0 := by simp [Equations.value_x,h.bolt_b]

omit h in
include o in
theorem ell_pos {s : ℝ} (hs : 0 < s) : 0 < g.value ell s := by
  change 0 < g.w s * ((g.b s * ((g.a s)⁻¹ * (g.a s)⁻¹)) *
    (g.b s * ((g.a s)⁻¹ * (g.a s)⁻¹)))
  have := o.w_pos s hs
  have := o.b_pos s hs
  have := o.a_pos s hs
  positivity

include o

theorem continuous_ell : ContinuousOn (g.value ell) (Ici 0) := by
  have he : g.value ell = fun s => g.w s * g.value x s / g.value D s := by
    funext s
    rw [Equations.value_x,Equations.value_D]
    change g.w s * ((g.b s * ((g.a s)⁻¹ * (g.a s)⁻¹)) *
      (g.b s * ((g.a s)⁻¹ * (g.a s)⁻¹))) = _
    simp only [div_eq_mul_inv]; ring
  rw [he]
  apply (h.regular_w.mul h.regular_x.continuous.continuousOn).div h.regular_D.continuous.continuousOn
  intro s hs
  change 0 ≤ s at hs
  rcases eq_or_lt_of_le hs with rfl | ht
  · linarith [h.bolt_size.1]
  · rw [Equations.value_D]; exact (sq_pos_of_pos (o.a_pos s ht)).ne'

theorem increasing_x {s : ℝ} (hs : 0 < s) : 0 < deriv (g.value x) s := by
  have hu := (h.shape s hs).1
  change 0 < g.b s * (g.β s - g.α s) at hu
  rw [o.dx hs]
  exact mul_pos (by linarith [x_pos o hs]) (pos_of_mul_pos_right hu (o.b_pos s hs).le)

theorem comparisonField : ∃ sf, ComparisonField g.w g.e sf := by
  have mono : StrictMonoOn g.e (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) h.regular_e.continuous.continuousOn
    rw [interior_Ici]
    intro s hs
    rw [(o.potential s hs).deriv]
    exact h.increasing_potential s hs
  obtain ⟨t,ht,hpos⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h.end_e.eventually_gt_atTop 0)).exists
  obtain ⟨sf,hsf,zero⟩ := intermediate_value_Icc ht.le h.regular_e.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (g.e 0) (g.e t) from ⟨h.bolt_e.le,hpos.le⟩)
  have hp : 0 < sf := lt_of_le_of_ne hsf.1 (by rintro rfl; exact h.bolt_e.ne zero)
  refine ⟨sf, o.w_pos, h.regular_e.continuous, fun s hs => (o.potential s hs).differentiableAt,
    hp, zero, ?_, ?_, ?_⟩
  · rw [(o.potential sf hp).deriv]; exact h.increasing_potential sf hp
  · intro s hs hl
    simpa only [zero] using mono hs hp.le hl
  · intro s hr
    simpa only [zero] using mono hp.le (hp.trans hr).le hr

omit o in
theorem z_agrees {s : ℝ} (hs : 0 < s) : Z =ᶠ[𝓝 s] g.value z := by
  filter_upwards [lt_mem_nhds hs] with t ht using h.interior_z t ht

theorem solves_nodal : Solves (g.value ell) (g.value V) (nodal Z) := by
  have agree {s : ℝ} (hs : 0 < s) : nodal Z =ᶠ[𝓝 s] g.value q := by
    filter_upwards [h.z_agrees hs] with t ht
    change Z t+1 = g.value z t+ ((1 : ℕ) : ℝ)
    simp only [ht, Nat.cast_one]
  constructor
  · exact fun s hs => (h.regular_nodal.differentiable (by norm_num)) s
  · intro s hs
    rw [(agree hs).eq_of_nhds]
    apply (o.nodalEquation.flux s hs).congr_of_eventuallyEq
    filter_upwards [(agree hs).deriv] with t ht using congrArg (g.value ell t * ·) ht

end BoundaryData
end TwoRadius.Orbit

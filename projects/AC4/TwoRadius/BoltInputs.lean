import TwoRadius.BoltPotential
import TwoRadius.BoltShape

open Set Filter Topology
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula

namespace SmoothBolt
variable {g : Profile} {B C : ℝ → ℝ} {n : ℕ} {r v : ℝ}
    (b : SmoothBolt g B C n) (o : Equations g) (ac : ConicalSlopes g r v) (bounds : EndControl g)
include b o ac bounds

/-- The weight is one and both bolt radius bounds follow from the two-radius
equations, smooth singular orbit and differentiated short-axis conical end. -/
theorem bolt_bounds : n=1 ∧ 0<deriv g.F 0 ∧ 4≤g.value D 0 ∧
    g.value D 0≤6/(deriv g.F 0+1/2) ∧ g.value D 0<12 := by
  have he := (b.potential_signs o ac bounds).1
  have hf : 0<deriv g.F 0 := by linarith [b.potential_jet o]
  obtain ⟨hn,_,lo,hi⟩ := b.weight_and_shape o ac bounds hf
  refine ⟨hn,hf,lo,hi,hi.trans_lt ((div_lt_iff₀ (by linarith)).mpr (by linarith))⟩

/-- The regularized profile satisfies every field of the original Section 5
input structure. In particular the boundary value of the ratio is derived. -/
theorem sectionInputs : SectionInputs g (g.regZ B C) := by
  obtain ⟨hn,hf,lo,_,hi⟩ := b.bolt_bounds o ac bounds
  have shapes := (b.weight_and_shape o ac bounds hf).2.1
  have signs := b.potential_signs o ac bounds
  refine ⟨b.smooth_D.of_le (by norm_num),b.smooth_x.of_le (by norm_num),b.smooth_Z.of_le (by norm_num),
    b.e_smooth.of_le (by norm_num),b.w_cont.continuousOn,fun _ ht => b.Z_interior o ht,
    b.b_zero,b.w_zero,⟨lo,hi⟩,?_,signs.1,signs.2,fun _ ht => (b.axis_order o ac bounds ht).1,
    fun s ht => ⟨(b.axis_order o ac bounds ht).2,shapes s ht⟩,fun _ ht => b.upper_ratio o ac bounds ht,
    ?_,ac.potential_escape,?_⟩
  · rw [b.ratio_at_bolt o,hn]; norm_num
  · exact (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp ac.radius_escape |>.congr
      (fun t => (Equations.value_D (g := g) (s := t)).symm)
  · filter_upwards [ac.horizontal_limit.eventually (lt_mem_nhds ac.slope_positive),
      eventually_gt_atTop (0:ℝ)] with s ha hs
    rw [b.Z_interior o hs]
    change 0 < g.α s*(g.a s*g.a s)*(g.b s)⁻¹
    rw [o.radius_derivative hs] at ha
    exact mul_pos (mul_pos (pos_of_mul_pos_right ha (o.a_pos s hs).le)
      (mul_pos (o.a_pos s hs) (o.a_pos s hs))) (inv_pos.mpr (o.b_pos s hs))

end SmoothBolt
end TwoRadius.Orbit

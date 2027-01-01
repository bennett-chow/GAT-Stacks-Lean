import TwoRadius.OrbitOrder

open Set Filter Topology
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula

namespace SmoothBolt
variable {g : Profile} {B C : ℝ → ℝ} {n : ℕ} {r v : ℝ}
    (b : SmoothBolt g B C n) (o : Equations g) (ac : ConicalSlopes g r v) (bounds : EndControl g)
include b o ac bounds

theorem drift_slope {s : ℝ} (hs : 0<s) : 1/2 < deriv g.P s := by
  have hδ := (b.axis_order o ac bounds hs).2
  change 0<g.b s*(g.β s-g.α s) at hδ
  have hd := pos_of_mul_pos_right hδ (o.b_pos s hs).le
  rw [(o.radial s hs).deriv]
  orbit_simp
  by_cases h : g.α s = 0
  · rw [h] at hd ⊢; nlinarith [sq_pos_of_pos (by linarith : 0<g.β s)]
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (g.β s)]

/-- P'=1/2+2α²+β² and the simple collapse give a unique centre P(m)=0.
The affine drift s↦(s-m)/2 strictly separates the two sides. -/
theorem drift_centre : ∃ m, 0<m ∧ g.P m=0 ∧
    (∀ s, 0<s → s<m → g.P s < (s-m)/2) ∧
    (∀ s, m<s → (s-m)/2 < g.P s) := by
  let L := fun s => s*(g.F s-2*(deriv g.a s/g.a s))-deriv g.b s/B s
  have hc : Continuous L := by
    have := b.smooth_F.continuous
    have := b.a_smooth.continuous
    have := b.a_smooth.continuous_deriv (by simp)
    have := b.smooth_b.continuous_deriv (by simp)
    have := b.B_smooth.continuous
    have ha : ∀ s, g.a s≠0 := fun s => (b.a_positive s).ne'
    have hb : ∀ s, B s≠0 := fun s => (b.B_positive s).ne'
    unfold L; fun_prop
  have eqL {s : ℝ} (hs : 0<s) : L s=s*g.P s := by
    unfold L
    rw [o.drift s hs,o.radius_derivative hs,(o.radius_b s hs).deriv,b.b_factor]
    field_simp [(b.a_positive s).ne',(b.B_positive s).ne']
  have hl0 : L 0<0 := by simp [L,b.b'_zero,b.circle_weight,b.n_pos.ne']
  have ev : ∀ᶠ s in 𝓝[>] 0, L s<0 := (hc.continuousAt.eventually (gt_mem_nhds hl0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,ha,hl⟩ := ((show ∀ᶠ s:ℝ in 𝓝[>] 0, 0<s from self_mem_nhdsWithin).and ev).exists
  rw [eqL ha] at hl
  have hpa : g.P a<0 := neg_of_mul_neg_right hl ha.le
  let G := fun t => g.P t - t/2
  have dG {t : ℝ} (ht : 0<t) : HasDerivAt G (deriv g.P t-1/2) t := by
    exact ((o.radial t ht).differentiableAt.hasDerivAt.sub ((hasDerivAt_id t).div_const 2))
  have mono : StrictMonoOn G (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun t ht => (dG ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro t ht; rw [(dG ht).deriv]; exact sub_pos.mpr (b.drift_slope o ac bounds ht)
  let t := a-2*g.P a+1
  have hat : a<t := by dsimp [t]; linarith
  have hpt : 0<g.P t := by
    have hi := mono ha (ha.trans hat) hat
    change g.P a-a/2 < g.P t-t/2 at hi
    dsimp [t] at *; linarith
  obtain ⟨m,hm,hpm⟩ := intermediate_value_Icc hat.le
    (show ContinuousOn g.P (Icc a t) from fun j hj => (o.radial j (ha.trans_le hj.1)).continuousAt.continuousWithinAt)
    (show 0 ∈ Icc (g.P a) (g.P t) from ⟨hpa.le,hpt.le⟩)
  have hm0 := ha.trans_le hm.1
  refine ⟨m,hm0,hpm,?_,?_⟩
  · intro j hj hjm
    have hh := mono hj hm0 hjm
    change g.P j-j/2<g.P m-m/2 at hh
    linarith
  · intro j hmj
    have hh := mono hm0 (hm0.trans hmj) hmj
    change g.P m-m/2<g.P j-j/2 at hh
    linarith

end SmoothBolt
end TwoRadius.Orbit

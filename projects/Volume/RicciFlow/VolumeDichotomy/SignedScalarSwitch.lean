import RicciFlow.VolumeDichotomy.AnalyticWeightEstimates
import Mathlib.Analysis.Convex.Deriv

/-! # Scalar estimates for the smooth maximum and switch in §4 -/
open Set Filter Topology
namespace RicciFlow.VolumeDichotomy

private theorem convex_tangent_below {J : ℝ → ℝ} (hJ : ConvexOn ℝ univ J)
    (hd : Differentiable ℝ J) (x y : ℝ) : J x + deriv J x * (y-x) ≤ J y := by
  rcases lt_trichotomy x y with h | rfl | h
  · have ha := hJ.deriv_le_slope (mem_univ x) (mem_univ y) h (hd x)
    rw [slope_def_field] at ha
    linarith [(le_div_iff₀ (sub_pos.mpr h)).mp ha]
  · simp
  · have ha := hJ.slope_le_deriv (mem_univ y) (mem_univ x) h (hd x)
    rw [slope_def_field] at ha
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp ha]

/-- Every smooth convex ramp agreeing with the two linear tails has slopes in [0,1],
intercept in [0,r], and exceeds the exact positive part by at most r. -/
theorem signed_ramp_bounds {J : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hJ : ConvexOn ℝ univ J)
    (hd : Differentiable ℝ J) (hleft : ∀ x ≤ -r, J x = 0) (hright : ∀ x ≥ r, J x = x)
    (s : ℝ) : 0 ≤ deriv J s ∧ deriv J s ≤ 1 ∧
      0 ≤ J s-s*deriv J s ∧ J s-s*deriv J s ≤ r ∧
      max s 0 ≤ J s ∧ J s ≤ max s 0 + r := by
  have hmono := hJ.monotoneOn_deriv (fun x _ => hd x)
  have hslopes (q : ℝ) : 0 ≤ deriv J q ∧ deriv J q ≤ 1 ∧ max q 0 ≤ J q := by
    let a := min (-r) q - 1
    let b := max r q + 1
    have hal : a < -r := by dsimp [a]; linarith [min_le_left (-r) q]
    have haq : a ≤ q := by dsimp [a]; linarith [min_le_right (-r) q]
    have hbr : r < b := by dsimp [b]; linarith [le_max_left r q]
    have hqb : q ≤ b := by dsimp [b]; linarith [le_max_right r q]
    have ha : J =ᶠ[𝓝 a] fun _ => 0 := (gt_mem_nhds hal).mono fun x h => hleft x h.le
    have hb : J =ᶠ[𝓝 b] id := (lt_mem_nhds hbr).mono fun x h => hright x h.le
    have hda : deriv J a = 0 := by rw [ha.deriv_eq, deriv_const]
    have hdb : deriv J b = 1 := by rw [hb.deriv_eq, deriv_id]
    have hab := hmono (mem_univ a) (mem_univ q) haq
    have hbc := hmono (mem_univ q) (mem_univ b) hqb
    rw [hda] at hab
    rw [hdb] at hbc
    have h₁ := convex_tangent_below hJ hd a q
    have h₂ := convex_tangent_below hJ hd b q
    rw [hda, hleft a hal.le] at h₁
    rw [hdb, hright b hbr.le] at h₂
    exact ⟨hab, hbc, max_le (by linarith) (by linarith)⟩
  obtain ⟨h₀, h₁, hmax⟩ := hslopes s
  have hm : s*deriv J s ≤ max s 0 := by
    by_cases hs : 0 ≤ s
    · rw [max_eq_left hs]
      simpa using mul_le_mul_of_nonneg_left h₁ hs
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) h₀).trans (le_max_right _ _)
  have ht := convex_tangent_below hJ hd s 0
  have hbound := convex_tangent_below hJ hd 0 r
  rw [hright r le_rfl] at hbound
  have hz := mul_nonneg (hslopes 0).1 hr.le
  exact ⟨h₀, h₁, by linarith [hm.trans hmax], by linarith, hmax, by linarith⟩

/-- The undifferentiated scalar and transfer terms after applying the switched product rule
combine exactly as in (signed-scalar-cost). Primes denote derivatives with respect to S. -/
theorem signed_scalar_cost_identity (h h' h'' χ χ' χ'' U L QU QL H Z : ℝ) :
    h*χ*(QU-QL) + (U-L)*((h'*χ+h*χ')*H + (h''*χ+2*h'*χ'+h*χ'')*Z) +
      h*QL + L*(h'*H+h''*Z) =
      h*χ*QU + h*(1-χ)*QL +
        (χ*U+(1-χ)*L)*(h'*H+h''*Z)+(U-L)*(h*χ'*H+(h*χ''+2*h'*χ')*Z) := by ring

/-- A lower bound for H and small scalar-gradient cost retain half the negative slope margin
on the scalar switching interval. -/
theorem scalar_switch_derivative_margin {S p H Z dh ddh η : ℝ}
    (hZ : 0 ≤ Z) (hd : dh ≤ 0) (hdd : ddh ≤ (1 + p) * |dh| / S)
    (hH : η ≤ H) (hsmall : (1 + p) * Z / S ≤ η / 2) :
    dh*H+ddh*Z ≤ -(η/2)*|dh| := by
  have h₁ := mul_le_mul_of_nonneg_right hdd hZ
  have h₂ := mul_le_mul_of_nonneg_left hsmall (abs_nonneg dh)
  have h₃ := mul_le_mul_of_nonpos_left hH hd
  rw [abs_of_nonpos hd] at *
  simp only [div_eq_mul_inv] at h₁ h₂
  linarith only [h₁, h₂, h₃]

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCurvedRampReaction
import RicciFlow.VolumeDichotomy.SignedRampDissipation

/-! # Scalar reaction and the curved-ramp error on the inner ratio band -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

/-- Once the actual changing-slope reaction is known, its unused half remains
strictly favorable. On the right affine tail both scalar terms vanish identically. -/
theorem signed_ramp_cost_with_scalar_reaction
    {C d α β B W D : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β)
    (hD : 0 ≤ D) :
    ∃ c₂ c₃ : ℝ, 0 < c₂ ∧ 0 < c₃ ∧ ∀ N δ ρ q X c v Qa : ℝ,
      0 ≤ N → 0 < δ → 0 < ρ → ρ ≤ 1/2 → 0 ≤ X → X ≤ B → 0 ≤ c → c ≤ 1 →
      N*c ≤ D → |v| ≤ W → (q ≤ ρ/4 → β*δ ≤ -Qa) →
      ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
      let θ := deriv J q
      let J₂ := deriv (deriv J) q
      J₂ ≤ c₂*N*θ+c₃*δ*(1-θ) →
        C*J₂*(X^2+c^2*v^2)+((1-ρ)*(1-θ)+J q-q*θ)*Qa ≤
          (d/2)*θ*(N*X^2+α*c)+((1-ρ)/2)*(1-θ)*min Qa 0 := by
  obtain ⟨c₂,c₃,h₂,h₃,hpaid⟩ := signed_ramp_curvature_cost_absorbed
    (B := B) (W := W) hC hd hα hβ hD
  refine ⟨c₂,c₃,h₂,h₃,?_⟩
  intro N δ ρ q X c v Qa hN hδ hρ hρ' hX hXB hc hc1 hNc hv hreact J hJ θ J₂ hJ₂
  have hs := signed_ramp_bounds (show 0 < ρ/4 by positivity) hJ.convex
    (hJ.smooth.differentiable (by simp)) hJ.left_zero hJ.right_id q
  by_cases hq : q ≤ ρ/4
  · have hQ := hreact hq
    have hQ₀ : Qa ≤ 0 := by linarith only [hQ,mul_pos hβ hδ]
    have h := hpaid N δ ρ θ J₂ X c v Qa hN hδ.le hρ' hs.1 hs.2.1
      hX hXB hc hc1 hNc hv hJ₂ hQ
    have hj : 0 ≤ J q-q*θ := hs.2.2.1
    rw [min_eq_left hQ₀]
    nlinarith only [h,mul_nonpos_of_nonneg_of_nonpos hj hQ₀]
  · have he : J =ᶠ[𝓝 q] id := (lt_mem_nhds (lt_of_not_ge hq)).mono
      fun y hy => hJ.right_id y hy.le
    have hθ : θ = 1 := he.deriv_eq.trans (deriv_id q)
    have hzero : J₂ = 0 := by
      by_contra h
      exact hq ((hJ.second_derivative q).2 h)
    rw [hzero,hθ,he.self_of_nhds]
    simp only [id_eq,sub_self,mul_zero,zero_add,add_zero,zero_mul,mul_one]
    exact mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg hN (sq_nonneg X)) (mul_nonneg hα.le hc))

end RicciFlow.VolumeDichotomy

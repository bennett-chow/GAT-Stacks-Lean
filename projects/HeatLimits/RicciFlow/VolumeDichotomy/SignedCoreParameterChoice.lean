/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCoreCoercivity

/-! # Parameter choice for the signed reaction after the two divergence identities -/
namespace RicciFlow.VolumeDichotomy

/-- The same k, A, α and positive dissipation constant work throughout the fixed-gap
band for every sufficiently large N. The rotation defect contributes exactly N e.
The axial weight and the mixed-gradient term are retained on the left for the
two integral identities that supply their bounds. -/
theorem signed_core_parameters_after_divergence {C m W d : ℝ} (hC : 0 ≤ C)
    (hm : 0 < m) (hW : 0 < W) (hd : 0 < d) :
    ∃ K₁ K₂ α c₁ N₀ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < α ∧ 0 < c₁ ∧ 1 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ w b c K mixed X Y e : ℝ, m ≤ w → w ≤ W →
      |b| ≤ 1 → K₂*N*|b| ≤ 1 → 0 ≤ c → 0 ≤ K → 0 ≤ X → 0 ≤ Y → d*X^2 ≤ K+e →
      let k := K₁*N
      let A := K₂*N
      signedCorePolynomial w b c K N A α mixed (Y^2) + (4*w^2-k*b/w)*b - 4*mixed +
        C*(X^2+(1+k)*X*Y+|b| * X+|b| * Y+b^2+c) ≤
        -c₁*(k*b^2+A*Y^2+N*X^2+α*c)+N*e := by
  let B := max C (2+2*W)
  have hB := hC.trans (le_max_left C (2+2*W))
  obtain ⟨K₁,K₂,α,Na,hK₁,hK₂,hα,hNa,hpay⟩ := signed_dissipation_parameters
    (W := W) hB hm hW hd
  obtain ⟨Nb,hNb,hcore⟩ := signed_core_polynomial_coercive hm hW α
  let c₁ := min (1/(2*W)) (min (d/2) (2*m))
  have hc₁ : 0 < c₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨K₁,K₂,α,c₁,max Na Nb,hK₁,hK₂,hα,hc₁,hNa.trans (le_max_left _ _),?_⟩
  intro N hN w b c K mixed X Y e hw hWw hb hAb hc hK hX hY hrot k A
  have hN₁ := (le_max_left _ _).trans hN
  have hN₂ := (le_max_right _ _).trans hN
  have hNp := zero_lt_one.trans_le (hNa.trans hN₁)
  have hwp := hm.trans_le hw
  have hk : 0 < k := mul_pos hK₁ hNp
  have hA : 0 < A := mul_pos hK₂ hNp
  have hpoly := hcore N hN₂ A k w b c K mixed (Y^2) hA.le hw hWw hb hAb hK
  have hpaid := hpay N w b c X Y hN₁ hw hWw hc hX hY
  let L := X^2+(1+k)*X*Y+|b| * X+|b| * Y+b^2+c
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hcost := mul_le_mul_of_nonneg_right (show C ≤ B from le_max_left _ _) hL
  have htr := mul_le_mul_of_nonneg_right (show 2+2*W ≤ B from le_max_right _ _)
    (mul_nonneg (by linarith only [hNp] : 0 ≤ N+1) (sq_nonneg b))
  have hminw : c₁ ≤ 1/(2*w) :=
    (min_le_left _ _).trans (one_div_le_one_div_of_le (by positivity) (by linarith only [hWw]))
  have hminy : c₁ ≤ 1/w := hminw.trans
    (one_div_le_one_div_of_le hwp (by linarith only [hwp]))
  have hminx : c₁ ≤ d/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hminc : c₁ ≤ 2*w := ((min_le_right _ _).trans (min_le_right _ _)).trans
    (by linarith only [hw])
  have h₁ := mul_le_mul_of_nonneg_right hminw (mul_nonneg hk.le (sq_nonneg b))
  have h₂ := mul_le_mul_of_nonneg_right hminy (mul_nonneg hA.le (sq_nonneg Y))
  have h₃ := mul_le_mul_of_nonneg_right hminx (mul_nonneg hNp.le (sq_nonneg X))
  have h₄ := mul_le_mul_of_nonneg_right hminc (mul_nonneg hα.le hc)
  have hrot' := mul_le_mul_of_nonneg_left hrot hNp.le
  change B*((N+1)*b^2+X^2+(1+k)*X*Y+|b| * X+|b| * Y+b^2+c) ≤
    k/(2*w)*b^2+d*N/2*X^2+A/w*Y^2+2*α*w*c at hpaid
  dsimp only [L] at hcost
  have hdiv : 1/(2*w) = (1/w)/2 := by ring
  rw [hdiv] at h₁
  rw [show k/(2*w) = (k/w)/2 by ring] at hpaid
  linear_combination hpoly + hpaid + hcost + htr + hrot' + h₁ + h₂ + h₃ + h₄

end RicciFlow.VolumeDichotomy

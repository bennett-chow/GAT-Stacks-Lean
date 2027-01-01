/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCoreOperator
import RicciFlow.VolumeDichotomy.SignedDissipationEstimates

/-! # Uniform coefficient estimates for the signed core polynomial -/
namespace RicciFlow.VolumeDichotomy

/-- After reserving the axial divergence term, the lower-gap square and rotation
have favorable coefficients throughout the small-trace band. The coefficient
of the remaining trace square depends only on the fixed upper bound for w. -/
theorem signed_core_polynomial_coercive {m W : ℝ} (hm : 0 < m) (hW : 0 < W) (α : ℝ) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ A k w b c K mixed Y₂ : ℝ,
      0 ≤ A → m ≤ w → w ≤ W → |b| ≤ 1 → A*|b| ≤ 1 → 0 ≤ K →
      signedCorePolynomial w b c K N A α mixed Y₂ + (4*w^2-k*b/w)*b ≤
        -(k/w)*b^2+(2+2*W)*(N+1)*b^2-4*α*w*c-N*K+4*mixed-(2*A/w)*Y₂ := by
  let N₀ := 10+2*|α|+6*(1/m)+4*(1/m^2)
  have hi : 0 ≤ 1/m := by positivity
  have hii : 0 ≤ 1/m^2 := by positivity
  have hN₀ : 1 ≤ N₀ := by dsimp only [N₀]; linarith only [abs_nonneg α,hi,hii]
  refine ⟨N₀,hN₀,?_⟩
  intro N hN A k w b c K mixed Y₂ hA hw hcap hb hAb hK
  have hw₀ := hm.trans_le hw
  let r := b/w
  have hR : |r| ≤ 1/m := by
    rw [abs_div,abs_of_pos hw₀]
    exact div_le_div₀ zero_le_one hb hm hw
  have hAR : A*|r| ≤ 1/m := by
    rw [abs_div,abs_of_pos hw₀,mul_div_assoc']
    exact div_le_div₀ zero_le_one hAb hm hw
  have hr : A*r ≤ 1/m := (mul_le_mul_of_nonneg_left (le_abs_self _) hA).trans hAR
  have hrr : A*r^2 ≤ 1/m^2 := by
    have h := mul_le_mul hAR hR (abs_nonneg r) hi
    calc A*r^2 = (A*|r|)*|r| := by rw [mul_assoc,← sq,sq_abs]
         _ ≤ (1/m)*(1/m) := h
         _ = 1/m^2 := by ring
  let D := N+1/2+2*w-b-A*r^2/2
  have hd₁ : D ≤ (2+2*W)*(N+1) := by
    dsimp only [D]
    nlinarith only [mul_nonneg hA (sq_nonneg r), (abs_le.mp hb).1, hcap,
      hN₀.trans hN,mul_nonneg hW.le (zero_le_one.trans (hN₀.trans hN))]
  have hd₂ : 2*A*r ≤ D := by
    dsimp only [D,N₀] at *
    linarith only [hN,hr,hrr,(abs_le.mp hb).2,hw₀,hi,hii,abs_nonneg α]
  have hdK : -2-4*w+4*b-2*N+2*α+A*(4*r+2*r^2) ≤ -N := by
    dsimp only [N₀] at hN
    nlinarith only [hr,hrr,hN,(abs_le.mp hb).2,hw₀,le_abs_self α,hi,hii]
  have hax : -4*w^2*b+(4*w^2-k*b/w)*b = -(k/w)*b^2 := by ring
  dsimp only [signedCorePolynomial]
  rw [show 4*b/w = 4*r by dsimp only [r]; ring]
  change -4*w^2*b+(N+1/2+2*w-b)*(b^2-c^2)-4*α*w*c+
    A*(2*r*c^2-r^2*(b^2-c^2)/2)+
    (-2-4*w+4*b-2*N+2*α+A*(4*r+2*r^2))*K+4*mixed-(2*A/w)*Y₂+
    (4*w^2-k*b/w)*b ≤ _
  have htrace := mul_le_mul_of_nonneg_right hd₁ (sq_nonneg b)
  have hgap := mul_le_mul_of_nonneg_right hd₂ (sq_nonneg c)
  dsimp only [D] at htrace hgap
  linarith only [hax,htrace,hgap,mul_le_mul_of_nonneg_right hdK hK]

end RicciFlow.VolumeDichotomy

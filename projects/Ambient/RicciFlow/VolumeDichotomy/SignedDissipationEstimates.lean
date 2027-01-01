import RicciFlow.VolumeDichotomy.SignedReactionAlgebra

/-! # Uniform Young estimates for the signed curvature multiplier

This is the parameter choice after the two integrations by parts in (signed-dissipation).
The constants are fixed from the scalar band before choosing N or the size of the
simple-eigenvalue neighborhood. -/
namespace RicciFlow.VolumeDichotomy

private theorem weighted_mixed_square {a : ℝ} (ha : 0 < a) (b x y : ℝ) :
    b*x*y ≤ a/4*x^2 + b^2/a*y^2 := by
  field_simp [ha.ne']
  nlinarith only [sq_nonneg (a*x-2*b*y)]

/-- The errors in b, X, Y and c are absorbed by half the available squares. Both k and A
are constant multiples of N, with multipliers independent of the size of the neighborhood. -/
theorem signed_dissipation_parameters {C m W d : ℝ} (hC : 0 ≤ C) (hm : 0 < m)
    (hW : 0 < W) (hd : 0 < d) :
    ∃ K₁ K₂ α N₀ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < α ∧ 1 ≤ N₀ ∧
      ∀ (N w b c X Y : ℝ), N₀ ≤ N → m ≤ w → w ≤ W → 0 ≤ c → 0 ≤ X → 0 ≤ Y →
        let k := K₁*N
        let A := K₂*N
        C*((N+1)*b^2 + X^2 + (1+k)*X*Y + |b| * X + |b| * Y + b^2 + c) ≤
          k/(2*w)*b^2 + d*N/2*X^2 + A/w*Y^2 + 2*α*w*c := by
  let K := 8*W*(C+1)
  let B := C*(1+K)
  let P := W*(B^2/d + C + 1)
  let α := (C+1)/m
  have hK : 0 < K := by dsimp [K]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have ha : 0 < α := by dsimp [α]; positivity
  refine ⟨K, P, α, max 1 (8*(C+1)/d), hK, hP, ha, le_max_left _ _, ?_⟩
  intro N w b c X Y hN hmw hwW hc hX hY
  dsimp only
  have hN₁ : 1 ≤ N := (le_max_left _ _).trans hN
  have hN₀ : 0 ≤ N := by linarith
  have hw := hm.trans_le hmw
  have hNd := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hN)
  have hmix : C*(1+K*N)*X*Y ≤ N*(d/4*X^2 + B^2/d*Y^2) := by
    calc
      _ ≤ (N*B)*X*Y := by
        apply mul_le_mul_of_nonneg_right _ hY
        apply mul_le_mul_of_nonneg_right _ hX
        dsimp [B]
        nlinarith only [mul_le_mul_of_nonneg_left hN₁ hC]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (weighted_mixed_square hd B X Y) hN₀
        linarith only [hh]
  have hbX : 2*|b| * X ≤ b^2+X^2 := by nlinarith [sq_nonneg (|b|-X), sq_abs b]
  have hbY : 2*|b| * Y ≤ b^2+Y^2 := by nlinarith [sq_nonneg (|b|-Y), sq_abs b]
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hbX hbY) hC
  have hkb : C*(N+3) ≤ K*N/(2*w) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*w)).2
    dsimp [K]
    have h₁ : N+3 ≤ 4*N := by linarith
    have h₂ := mul_le_mul h₁ hwW hw.le (by positivity : 0 ≤ 4*N)
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hC, mul_nonneg hW.le hN₀]
  have hpx : 3*C/2 + N*d/4 ≤ d*N/2 := by linarith only [hNd, hC]
  have hpy : C/2 + N*(B^2/d) ≤ P*N/w := by
    apply (le_div_iff₀ hw).2
    have hz : 0 ≤ B^2/d := by positivity
    have hcoeff : C/2 + N*(B^2/d) ≤ N*(B^2/d+C+1) := by
      nlinarith only [mul_le_mul_of_nonneg_right hN₁ hC,hN₁,hC]
    have hprod := mul_le_mul hcoeff hwW hw.le (by positivity : 0 ≤ N*(B^2/d+C+1))
    dsimp [P]
    linarith only [hprod]
  have hα : C ≤ 2*α*w := by
    have he : α*m = C+1 := div_mul_cancel₀ _ hm.ne'
    nlinarith only [he, mul_le_mul_of_nonneg_left hmw ha.le, hC]
  nlinarith only [hmix, hsum, mul_le_mul_of_nonneg_right hkb (sq_nonneg b),
    mul_le_mul_of_nonneg_right hpx (sq_nonneg X), mul_le_mul_of_nonneg_right hpy (sq_nonneg Y),
    mul_le_mul_of_nonneg_right hα hc]

/-- In the switch region a quadratic lower-gap error is absorbed by the linear reaction. -/
theorem signed_switch_scalar_reaction {w b c m : ℝ} (hw : m ≤ w)
    (hb : 0 ≤ b) (hc : c ^ 2 ≤ 2 * m * b) :
    -2*w*b-(b^2-c^2)/2 ≤ -m*b := by
  nlinarith [mul_le_mul_of_nonneg_right hw hb, sq_nonneg b]

end RicciFlow.VolumeDichotomy

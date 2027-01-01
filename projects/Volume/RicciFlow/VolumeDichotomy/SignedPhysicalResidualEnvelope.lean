/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedGeometricCoreCoercivity

/-! # Absorption of the eight physical errors in the two divergence formulas -/
namespace RicciFlow.VolumeDichotomy

/-- A single coefficient depending only on the fixed scalar band bounds the
ray and Bianchi errors. In particular the coefficient of the Gaussian error
also precedes the joining scale and the differentiated multiplier. -/
theorem signed_physical_residual_envelope (C : ℝ) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k B e X Y G N Db Nb Rw Rb Qν Err Q H Om c J : ℝ),
      0 ≤ k → B ∈ Set.Icc 0 1 → e ∈ Set.Icc 0 1 → X ∈ Set.Icc 0 C →
      Y ∈ Set.Icc 0 C → G ∈ Set.Icc 0 C → N ∈ Set.Icc 0 (C*(X+e)) →
      Db ∈ Set.Icc 0 (Y+C*B) → Nb ∈ Set.Icc 0 (Y+C*B*N) →
      Rw ∈ Set.Icc 0 (C*e) → Rb ∈ Set.Icc 0 (C*e) → Qν ∈ Set.Icc 0 (C*e) →
      Err ≤ C*e*G → Q ≤ 4*X → H ∈ Set.Icc 0 (4*X) → Om ≤ 4*C^2+C →
      0 ≤ c → 0 ≤ J →
      32*Om*X^2+2*C*B*G*Db+Err+4*Rw*Rb+4*N*Nb+8*C*Rw*Qν+
        C*k*Y*(Q+H)+8*C*N*H ≤
        A*(X^2+(1+k)*X*Y+B*X+B*Y+B^2+c)+A*e ∧
      8*Om*X*J ≤ A*J*(X+c*G) := by
  let A := 1000*(1+C)^4
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A,hA,?_⟩
  intro k B e X Y G N Db Nb Rw Rb Qν Err Q H Om c J hk hB he hX hY hG hN hDb hNb
    hRw hRb hQν hErr hQ hH hOm hc hJ
  obtain ⟨hB₀,hB₁⟩ := hB
  obtain ⟨he₀,he₁⟩ := he
  obtain ⟨hX₀,hX₁⟩ := hX
  obtain ⟨hY₀,hY₁⟩ := hY
  obtain ⟨hG₀,hG₁⟩ := hG
  obtain ⟨hN₀,hN₁⟩ := hN
  let W := X^2+(1+k)*X*Y+B*X+B*Y+B^2+c+e
  have budget : X^2 ≤ W ∧ X*Y ≤ W ∧ B*Y ≤ W ∧ B^2 ≤ W ∧ e ≤ W ∧ k*Y*X ≤ W := by
    dsimp only [W]
    repeat' constructor
    all_goals rw [← sub_nonneg]; ring_nf; positivity
  obtain ⟨bx,bxy,bby,bb,be,bk⟩ := budget
  have hw : 0 ≤ W := he₀.trans be
  have he2 : e^2 ≤ e := by nlinarith only [mul_le_mul_of_nonneg_left he₁ he₀]
  have n2 : N^2 ≤ 2*C^2*(X^2+e) := by
    have h := (sq_le_sq₀ hN₀ (by positivity)).mpr hN₁
    have h' : (X+e)^2 ≤ 2*(X^2+e) := by nlinarith only [sq_nonneg (X-e),he2]
    nlinarith only [h,mul_le_mul_of_nonneg_left h' (sq_nonneg C)]
  have n2W : N^2 ≤ 4*C^2*W := n2.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add bx be) (show 0 ≤ 2*C^2 by positivity)])
  have t₁ : 32*Om*X^2 ≤ 32*(4*C^2+C)*W := by
    calc _ ≤ 32*(4*C^2+C)*X^2 := by gcongr
         _ ≤ _ := by gcongr
  have bdb : B*Db ≤ (1+C)*W := by
    nlinarith only [mul_le_mul_of_nonneg_left hDb.2 hB₀,bby,mul_le_mul_of_nonneg_left bb hC₀]
  have t₂ : 2*C*B*G*Db ≤ 2*C^2*(1+C)*W := by
    calc _ = (2*C*G)*(B*Db) := by ring
         _ ≤ (2*C*C)*((1+C)*W) := mul_le_mul (by gcongr) bdb
           (mul_nonneg hB₀ hDb.1) (by positivity)
         _ = _ := by ring
  have t₃ : Err ≤ C^2*W := hErr.trans (by
    calc C*e*G ≤ C*W*C := by gcongr
         _ = _ := by ring)
  have rad (s : ℝ) (hs : s ∈ Set.Icc 0 (C*e)) : Rw*s ≤ C^2*W := by
    have h := mul_le_mul hRw.2 hs.2 hs.1 (by positivity : 0 ≤ C*e)
    nlinarith only [h,mul_le_mul_of_nonneg_left (he2.trans be) (sq_nonneg C)]
  have t₄ := rad Rb hRb
  have t₆ := mul_le_mul_of_nonneg_left (rad Qν hQν) hC₀
  have ny : N*Y ≤ C*(1+C)*W := by
    have ey := mul_le_mul be hY₁ hY₀ hw
    nlinarith only [mul_le_mul_of_nonneg_right hN₁ hY₀,
      mul_le_mul_of_nonneg_left bxy hC₀,mul_le_mul_of_nonneg_left ey hC₀]
  have t₅ : N*Nb ≤ (C*(1+C)+4*C^3)*W := by
    have bnn := mul_le_mul_of_nonneg_right hB₁ (sq_nonneg N)
    nlinarith only [mul_le_mul_of_nonneg_left hNb.2 hN₀,ny,
      mul_le_mul_of_nonneg_left bnn hC₀,mul_le_mul_of_nonneg_left n2W hC₀]
  have t₇ : C*k*Y*(Q+H) ≤ 8*C*W := by
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hQ hH.2) (show 0 ≤ C*k*Y by positivity),
      mul_le_mul_of_nonneg_left bk hC₀]
  have hhs := (sq_le_sq₀ hH.1 (show 0 ≤ 4*X by positivity)).mpr hH.2
  have t₈ : C*N*H ≤ C*(2*C^2+8)*W := by
    have hnh : N*H ≤ (2*C^2+8)*W := by
      nlinarith only [sq_nonneg (N-H),n2W,hhs,bx]
    nlinarith only [mul_le_mul_of_nonneg_left hnh hC₀]
  have spare : 0 ≤ A-(32*(4*C^2+C)+2*C^2*(1+C)+C^2+4*C^2+
      4*(C*(1+C)+4*C^3)+8*C^3+8*C+8*C*(2*C^2+8)) := by
    dsimp only [A]
    ring_nf
    positivity
  constructor
  · rw [← mul_add]
    change _ ≤ A*W
    nlinarith only [t₁,t₂,t₃,t₄,t₅,t₆,t₇,t₈,mul_nonneg spare hw]
  have hom : 8*Om ≤ A := by
    have h : 0 ≤ A-8*(4*C^2+C) := by dsimp only [A]; ring_nf; positivity
    linarith only [hOm,h]
  calc 8*Om*X*J ≤ A*X*J := by gcongr
       _ ≤ A*J*(X+c*G) := by
         nlinarith only [mul_nonneg (mul_nonneg hA.le hJ) (mul_nonneg hc hG₀)]

end RicciFlow.VolumeDichotomy

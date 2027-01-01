import IndexTheory.SpinCIndex.EnergyHeat
import IndexTheory.SpinCIndex.HeatSeries

/-!
# Quantitative heat factorization through the original resolvent powers

The multiplier (1+r)^p exp(-tr) is bounded at positive time. Consequently the
same heat operator factors through the p-th power of its original resolvent.
Geometric Sobolev regularity of that resolvent power can then be applied to
arbitrary L² inputs, without assuming a smooth-kernel estimate.
-/

noncomputable section

namespace Real

/-- A shifted polynomial heat multiplier has an explicit bound. -/
theorem one_add_pow_mul_heat_le {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (p : ℕ) :
    (r + 1) ^ p * Real.exp (-t * r) ≤
      Real.exp t * ((p.factorial : ℝ) / (t / 2) ^ p) := by
  have hh := pow_mul_exp_neg_mul_le_halfTime (show 0 ≤ r + 1 by positivity) ht p
  have hex : Real.exp (-(t / 2) * (r + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hc : 0 ≤ (p.factorial : ℝ) / (t / 2) ^ p := by positivity
  have heq : (r + 1) ^ p * Real.exp (-t * r) =
      Real.exp t * ((r + 1) ^ p * Real.exp (-t * (r + 1))) := by
    rw [mul_left_comm, ← Real.exp_add]
    rw [show t + -t * (r + 1) = -t * r by ring]
  rw [heq]
  exact mul_le_mul_of_nonneg_left (hh.trans ((mul_le_mul_of_nonneg_left hex hc).trans_eq
    (mul_one _))) (Real.exp_pos _).le

end Real

namespace HilbertBasis

variable {ι 𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The original-basis shifted heat multiplier, with its actual bounded map. -/
def shiftedHeat (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (p : ℕ) (t : ℝ) (ht : 0 < t) : H →L[𝕜] H :=
  b.boundedDiagonal (fun j => (((rate j + 1) ^ p * Real.exp (-t * rate j) : ℝ) : 𝕜))
    (show 0 ≤ Real.exp t * ((p.factorial : ℝ) / (t / 2) ^ p) by positivity)
    (fun j => by
      rw [RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg
        (pow_nonneg (by linarith [hrate j]) p) (Real.exp_pos _).le)]
      exact Real.one_add_pow_mul_heat_le (hrate j) ht p)

/-- Exact coefficients of the same bounded multiplier. -/
theorem shiftedHeat_repr (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (p : ℕ) (t : ℝ) (ht : 0 < t) (u : H) (j : ι) :
    b.repr (b.shiftedHeat rate hrate p t ht u) j =
      (((rate j + 1) ^ p * Real.exp (-t * rate j) : ℝ) : 𝕜) * b.repr u j :=
  b.boundedDiagonal_repr _ _ _ u j

/-- Quantitative operator bound, valid at every positive time. -/
theorem shiftedHeat_norm_le (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (p : ℕ) (t : ℝ) (ht : 0 < t) :
    ‖b.shiftedHeat rate hrate p t ht‖ ≤
      Real.exp t * ((p.factorial : ℝ) / (t / 2) ^ p) :=
  b.boundedDiagonal_norm_le _ _ _

/-- A uniform t^(-p) bound for 0<t<=1, including p=0. -/
theorem shiftedHeat_smallTime_norm_le (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (p : ℕ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖b.shiftedHeat rate hrate p t ht‖ ≤
      (Real.exp 1 * (p.factorial : ℝ) * (2 : ℝ) ^ p) / t ^ p := by
  calc
    _ ≤ Real.exp t * ((p.factorial : ℝ) / (t / 2) ^ p) :=
      b.shiftedHeat_norm_le rate hrate p t ht
    _ ≤ Real.exp 1 * ((p.factorial : ℝ) / (t / 2) ^ p) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht1) (by positivity)
    _ = _ := by rw [div_pow]; field_simp

/-- The original resolvent power times the shifted multiplier equals the
original heat operator; the original resolvent eigenvector law is explicit. -/
theorem resolvent_pow_comp_shiftedHeat (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (R : H →L[𝕜] H)
    (hR : ∀ j, R (b j) = (((rate j + 1 : ℝ) : 𝕜)⁻¹) • b j)
    (p : ℕ) (t : ℝ) (ht : 0 < t) :
    (R ^ p).comp (b.shiftedHeat rate hrate p t ht) = b.spectralHeat rate hrate t.toNNReal := by
  have hpow (j : ι) : (R ^ p) (b j) = (((rate j + 1 : ℝ) : 𝕜)⁻¹) ^ p • b j := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ']
      change R ((R ^ p) (b j)) = _
      rw [ih, map_smul, hR, smul_smul, pow_succ]
  apply b.continuousLinearMap_ext
  intro j
  change (R ^ p) (b.boundedDiagonal _ _ _ (b j)) = _
  rw [b.boundedDiagonal_apply_basis, map_smul, hpow,
    b.spectralHeat_apply_basis, Real.coe_toNNReal t ht.le]
  have hn : ((rate j + 1 : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (ne_of_gt (by linarith [hrate j]))
  rw [smul_smul, RCLike.ofReal_mul, RCLike.ofReal_pow]
  have he : (((rate j + 1 : ℝ) : 𝕜) ^ p * (Real.exp (-t * rate j) : 𝕜)) *
      (((rate j + 1 : ℝ) : 𝕜)⁻¹) ^ p = (Real.exp (-rate j * t) : 𝕜) := by
    rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]
    rw [show -t * rate j = -rate j * t by ring]
  rw [he]

end HilbertBasis

namespace ContinuousLinearMap

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The factorization uses the SAME compact energy resolvent and heat family. -/
theorem energyResolvent_pow_comp_shiftedHeat (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (p : ℕ) (t : ℝ) (ht : 0 < t) :
    (energyResolvent i D h ^ p).comp
      ((energyEigenbasis i D h hc hd).shiftedHeat (energyEigenrate i D h)
        (energyEigenrate_nonneg i D h hd) p t ht) = energyHeat i D h hc hd t.toNNReal := by
  apply HilbertBasis.resolvent_pow_comp_shiftedHeat
  intro j
  rw [energyEigenbasis_apply, energyEigenrate_inv_add_one]

end ContinuousLinearMap

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorLinear
import RicciFlow.Analysis.Parabolic.LocalCylinder.MaximumPrinciple
import Mathlib.Algebra.Order.Chebyshev

/-!
# A quartic barrier: quadratic decay at the initial time for zero initial data

Let `v` be continuous on a closed cylinder `[t₀, t₁] × B̄(y₁, ρ)` (`ρ ≤ 1`), `|v| ≤ M₀`, with
`v(t₀, ·) = 0`, and suppose `|(∂_t - Σ A^{ij} ∂_i ∂_j - drift · ∇) v| ≤ C (t - t₀)` in the open
cylinder, where `A` is positive semidefinite with entries bounded by `K` and `‖drift‖ ≤ K`.
Then `|v(t, y₁)| ≤ (M₀ b / ρ⁴ + C) (t - t₀)²`, with `b` depending only on the dimension `N`
and `K`. The barrier is

`Ψ(t, x) = (M₀ / ρ⁴) (‖x - y₁‖⁴ + a ‖x - y₁‖² (t - t₀) + b (t - t₀)²) + C (t - t₀)²`,

with `a = 12 N K + 4 K` and `b = a (N + 1) K`, and the comparison is the compact-cylinder
maximum principle `euclidean_cylinder_maximum_principle`, applied to `± v - Ψ` with bottom time
`t₀` itself.

## Main results

- `cylinderOperator_neg`: the coordinate operator commutes with negation.
- `cylinderOperator_quarticBarrier`: `2 C (t - t₀) ≤ (∂_t - L) Ψ` on the cylinder.
- `abs_le_of_quartic_barrier`: the quadratic decay bound above.
-/

open Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace RicciFlow.Analysis.Heat.InitialRegularityLocal

open RicciFlow.Analysis.Parabolic.LocalCylinder

section Neg

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The coordinate operator commutes with negation (no regularity is needed). -/
theorem cylinderOperator_neg (a b : ℝ) (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    cylinderOperator a b e A drift (fun s y => -u s y) t x =
      -cylinderOperator a b e A drift u t x := by
  unfold cylinderOperator
  have hf : fderiv ℝ (fun y => -u t y) = fun y => -fderiv ℝ (u t) y :=
    funext fun _ => fderiv_fun_neg
  have ht : (fun s => -u s x) = -(fun s => u s x) := rfl
  rw [ht, derivWithin.neg, hf, fderiv_fun_neg]
  simp only [neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

end Neg

variable {N : ℕ}

/-- The barrier coefficient `a = 12 N K + 4 K`. -/
def barrierCoeffA (N : ℕ) (K : ℝ) : ℝ := 12 * N * K + 4 * K

/-- The barrier coefficient `b = a (N + 1) K`. -/
def barrierCoeffB (N : ℕ) (K : ℝ) : ℝ := barrierCoeffA N K * (N + 1) * K

/-- The barrier coefficient `a` is nonnegative when `K ≥ 0`. -/
theorem barrierCoeffA_nonneg (N : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ barrierCoeffA N K := by
  unfold barrierCoeffA
  positivity

/-- The barrier coefficient `b` is nonnegative when `K ≥ 0`. -/
theorem barrierCoeffB_nonneg (N : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ barrierCoeffB N K := by
  unfold barrierCoeffB
  have := barrierCoeffA_nonneg N hK
  positivity

/-- The quartic barrier
`m (‖x - y₁‖⁴ + a ‖x - y₁‖² (t - t₀) + b (t - t₀)²) + C (t - t₀)²`. -/
def quarticBarrier (y₁ : EuclideanSpace ℝ (Fin N)) (t₀ m a b C : ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  m * ((‖x - y₁‖ ^ 2) ^ 2 + a * ‖x - y₁‖ ^ 2 * (t - t₀) + b * (t - t₀) ^ 2) + C * (t - t₀) ^ 2

section Barrier

variable (y₁ : EuclideanSpace ℝ (Fin N)) (t₀ m a b C : ℝ)

/-- The quartic barrier is smooth in space at every time. -/
theorem contDiff_quarticBarrier (t : ℝ) : ContDiff ℝ ∞ (quarticBarrier y₁ t₀ m a b C t) := by
  unfold quarticBarrier
  have hq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) => ‖x - y₁‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  fun_prop

/-- The time derivative of the quartic barrier. -/
theorem hasDerivAt_quarticBarrier_time (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s => quarticBarrier y₁ t₀ m a b C s x)
      (m * (a * ‖x - y₁‖ ^ 2 + 2 * b * (t - t₀)) + 2 * C * (t - t₀)) t := by
  unfold quarticBarrier
  have h1 : HasDerivAt (fun s : ℝ => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have h2 := h1.pow 2
  have h := ((((h1.const_mul (a * ‖x - y₁‖ ^ 2)).const_add ((‖x - y₁‖ ^ 2) ^ 2)).add
    (h2.const_mul b)).const_mul m).add (h2.const_mul C)
  convert h using 1
  norm_num
  ring

/-- The spatial derivative of the quartic barrier:
`m (4 ‖x - y₁‖² + 2 a (t - t₀)) ⟪x - y₁, ·⟫`. -/
theorem hasFDerivAt_quarticBarrier (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (quarticBarrier y₁ t₀ m a b C t)
      ((m * (4 * ‖x - y₁‖ ^ 2 + 2 * a * (t - t₀))) • innerSL ℝ (x - y₁)) x := by
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => ‖y - y₁‖ ^ 2)
      (2 • innerSL ℝ (x - y₁)) x := by
    simpa using ((hasFDerivAt_id x).sub_const y₁).norm_sq
  have h := (((hq.pow 2).add ((hq.const_mul a).mul_const (t - t₀))).add_const
    (b * (t - t₀) ^ 2)).const_mul m |>.add_const (C * (t - t₀) ^ 2)
  refine h.congr_fderiv ?_
  ext h'
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul]
  push_cast
  ring

/-- The spatial differential of the quartic barrier, as a function of the point. -/
theorem fderiv_quarticBarrier (t : ℝ) :
    fderiv ℝ (quarticBarrier y₁ t₀ m a b C t) =
      fun x => (m * (4 * ‖x - y₁‖ ^ 2 + 2 * a * (t - t₀))) • innerSL ℝ (x - y₁) :=
  funext fun x => (hasFDerivAt_quarticBarrier y₁ t₀ m a b C t x).fderiv

/-- The spatial Hessian of the quartic barrier:
`m (4 ‖x - y₁‖² + 2 a (t - t₀)) ⟪h, k⟫ + 8 m ⟪x - y₁, h⟫ ⟪x - y₁, k⟫`. -/
theorem fderiv_fderiv_quarticBarrier_apply (t : ℝ) (x h k : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fderiv ℝ (quarticBarrier y₁ t₀ m a b C t)) x h k =
      m * (4 * ‖x - y₁‖ ^ 2 + 2 * a * (t - t₀)) * ⟪h, k⟫ +
        8 * m * ⟪x - y₁, h⟫ * ⟪x - y₁, k⟫ := by
  rw [fderiv_quarticBarrier]
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => ‖y - y₁‖ ^ 2)
      (2 • innerSL ℝ (x - y₁)) x := by
    simpa using ((hasFDerivAt_id x).sub_const y₁).norm_sq
  have hc : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) => m * (4 * ‖y - y₁‖ ^ 2 + 2 * a * (t - t₀)))
      (m • ((4 : ℝ) • (2 • innerSL ℝ (x - y₁)))) x :=
    ((hq.const_mul 4).add_const (2 * a * (t - t₀))).const_mul m
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => innerSL ℝ (y - y₁))
      (innerSL ℝ) x := by
    have h := (innerSL ℝ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y₁)
    rwa [ContinuousLinearMap.comp_id] at h
  have hcf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) =>
      (m * (4 * ‖y - y₁‖ ^ 2 + 2 * a * (t - t₀))) • innerSL ℝ (y - y₁)) _ x := hc.smul hf
  have hinner : ∀ u w : EuclideanSpace ℝ (Fin N),
      ((innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) u) w =
        ⟪u, w⟫ := fun _ _ => rfl
  rw [hcf.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    nsmul_eq_mul, hinner]
  push_cast
  ring

end Barrier

private theorem sum_matrix_quadratic_le {A : Matrix (Fin N) (Fin N) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ i j, |A i j| ≤ K) (z : EuclideanSpace ℝ (Fin N)) :
    ∑ i, ∑ j, A i j * (z.ofLp i * z.ofLp j) ≤ N * K * ‖z‖ ^ 2 := by
  have h1 : ∑ i, ∑ j, A i j * (z.ofLp i * z.ofLp j) ≤
      ∑ i, ∑ j, K * (|z.ofLp i| * |z.ofLp j|) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc A i j * (z.ofLp i * z.ofLp j) ≤ |A i j * (z.ofLp i * z.ofLp j)| := le_abs_self _
      _ = |A i j| * (|z.ofLp i| * |z.ofLp j|) := by rw [abs_mul, abs_mul]
      _ ≤ K * (|z.ofLp i| * |z.ofLp j|) :=
          mul_le_mul_of_nonneg_right (hA i j) (by positivity)
  have h2 : ∑ i, ∑ j, K * (|z.ofLp i| * |z.ofLp j|) = K * (∑ i, |z.ofLp i|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum]
  have h3 : (∑ i, |z.ofLp i|) ^ 2 ≤ N * ‖z‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |z.ofLp i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at this
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using this
  calc _ ≤ _ := h1
    _ = K * (∑ i, |z.ofLp i|) ^ 2 := h2
    _ ≤ K * (N * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left h3 hK
    _ = N * K * ‖z‖ ^ 2 := by ring

/-- **The barrier is a supersolution with margin.** On `‖x - y₁‖ ≤ 1`, at times `t > t₀`, if
the entries of `A` are bounded by `K` and `‖drift‖ ≤ K`, then
`2 C (t - t₀) ≤ (∂_t - Σ A^{ij} ∂_i ∂_j - drift · ∇) Ψ`. -/
theorem cylinderOperator_quarticBarrier_ge {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    (y₁ : EuclideanSpace ℝ (Fin N)) {m K : ℝ} (C : ℝ) (hm : 0 ≤ m) (hK : 0 ≤ K)
    (A : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (drift : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) {t : ℝ}
    (ht : t ∈ Ioc t₀ t₁) {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x - y₁‖ ≤ 1)
    (hAK : ∀ i j, |A t x i j| ≤ K) (hd : ‖drift t x‖ ≤ K) :
    2 * C * (t - t₀) ≤ cylinderOperator t₀ t₁ (EuclideanSpace.basisFun (Fin N) ℝ) A drift
      (quarticBarrier y₁ t₀ m (barrierCoeffA N K) (barrierCoeffB N K) C) t x := by
  classical
  set a := barrierCoeffA N K with ha
  set b := barrierCoeffB N K with hb
  set e := EuclideanSpace.basisFun (Fin N) ℝ
  set z := x - y₁ with hz
  have hτ : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1.le
  have ha0 : 0 ≤ a := barrierCoeffA_nonneg N hK
  set c := m * (4 * ‖z‖ ^ 2 + 2 * a * (t - t₀)) with hc
  have hc0 : 0 ≤ c := by positivity
  unfold cylinderOperator
  rw [(hasDerivAt_quarticBarrier_time y₁ t₀ m a b C x t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc ht₀₁ t ⟨ht.1.le, ht.2⟩)]
  have hrw : ∀ i j, fderiv ℝ (fderiv ℝ (quarticBarrier y₁ t₀ m a b C t)) x (e i) (e j) =
      c * (if i = j then 1 else 0) + 8 * m * (z.ofLp i * z.ofLp j) := by
    intro i j
    rw [fderiv_fderiv_quarticBarrier_apply, OrthonormalBasis.inner_eq_ite,
      EuclideanSpace.inner_basisFun_real, EuclideanSpace.inner_basisFun_real]
    ring
  have hH : ∑ i, ∑ j, A t x i j *
      fderiv ℝ (fderiv ℝ (quarticBarrier y₁ t₀ m a b C t)) x (e i) (e j) ≤
        c * (N * K) + 8 * m * (N * K * ‖z‖ ^ 2) := by
    simp_rw [hrw, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i, ∑ j, A t x i j * (c * if i = j then 1 else 0) = c * ∑ i, A t x i i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    have h2 : ∑ i, A t x i i ≤ N * K := by
      calc ∑ i, A t x i i ≤ ∑ _i : Fin N, K :=
            Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hAK i i)
        _ = N * K := by simp
    have h3 : ∑ i, ∑ j, A t x i j * (8 * m * (z.ofLp i * z.ofLp j)) =
        8 * m * ∑ i, ∑ j, A t x i j * (z.ofLp i * z.ofLp j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h4 := sum_matrix_quadratic_le hK (hAK) z
    rw [h1, h3]
    have h5 : c * ∑ i, A t x i i ≤ c * (N * K) := mul_le_mul_of_nonneg_left h2 hc0
    have h6 : 8 * m * ∑ i, ∑ j, A t x i j * (z.ofLp i * z.ofLp j) ≤ 8 * m * (N * K * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  have hD : fderiv ℝ (quarticBarrier y₁ t₀ m a b C t) x (drift t x) ≤ c * K := by
    rw [fderiv_quarticBarrier]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hin : ⟪z, drift t x⟫ ≤ K := by
      calc ⟪z, drift t x⟫ ≤ ‖z‖ * ‖drift t x‖ := real_inner_le_norm _ _
        _ ≤ 1 * K := mul_le_mul hx hd (norm_nonneg _) zero_le_one
        _ = K := one_mul K
    exact mul_le_mul_of_nonneg_left hin hc0
  have hid : m * (a * ‖z‖ ^ 2 + 2 * b * (t - t₀)) - c * (N * K) - 8 * m * (N * K * ‖z‖ ^ 2) -
      c * K = 0 := by
    rw [hc, hb, ha]
    unfold barrierCoeffB barrierCoeffA
    ring
  linarith

private theorem le_of_quartic_barrier_aux {t₀ t₁ ρ K M₀ C : ℝ} (ht₀₁ : t₀ < t₁) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C) (hM₀ : 0 ≤ M₀) (y₁ : EuclideanSpace ℝ (Fin N))
    (A : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (drift : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hA : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ, (A t x).PosSemidef)
    (hAK : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ, ∀ i j, |A t x i j| ≤ K)
    (hdK : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ, ‖drift t x‖ ≤ K)
    (huc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) => u p.1 p.2)
      (Icc t₀ t₁ ×ˢ closedBall y₁ ρ))
    (hu0 : ∀ x ∈ closedBall y₁ ρ, u t₀ x = 0)
    (huM : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closedBall y₁ ρ, u t x ≤ M₀)
    (hut : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc t₀ t₁) t)
    (hux : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ, ContDiffAt ℝ 2 (u t) x)
    (hsrc : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ,
      cylinderOperator t₀ t₁ (EuclideanSpace.basisFun (Fin N) ℝ) A drift u t x ≤ C * (t - t₀)) :
    ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closedBall y₁ ρ,
      u t x ≤ quarticBarrier y₁ t₀ (M₀ / ρ ^ 4) (barrierCoeffA N K) (barrierCoeffB N K) C t x := by
  set m := M₀ / ρ ^ 4 with hmdef
  have hm : 0 ≤ m := by positivity
  set Ψ := quarticBarrier y₁ t₀ m (barrierCoeffA N K) (barrierCoeffB N K) C with hΨ
  have ha := barrierCoeffA_nonneg N hK
  have hb := barrierCoeffB_nonneg N hK
  have hΨlow : ∀ t, t₀ ≤ t → ∀ x, m * (‖x - y₁‖ ^ 2) ^ 2 ≤ Ψ t x := by
    intro t ht x
    have hτ : 0 ≤ t - t₀ := sub_nonneg.mpr ht
    simp only [hΨ, quarticBarrier]
    have : 0 ≤ m * (barrierCoeffA N K * ‖x - y₁‖ ^ 2 * (t - t₀) +
      barrierCoeffB N K * (t - t₀) ^ 2) + C * (t - t₀) ^ 2 := by positivity
    nlinarith
  have hΨc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) => Ψ p.1 p.2) := by
    simp only [hΨ, quarticBarrier]
    fun_prop
  have hneg : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closedBall y₁ ρ, u t x - Ψ t x ≤ 0 := by
    apply euclidean_cylinder_maximum_principle y₁ hρ A drift (fun t x => u t x - Ψ t x)
    · exact huc.sub hΨc.continuousOn
    · intro x hx
      rw [hu0 x hx]
      have := hΨlow t₀ le_rfl x
      have : 0 ≤ m * (‖x - y₁‖ ^ 2) ^ 2 := by positivity
      linarith
    · intro t ht x hx
      have hxρ : ‖x - y₁‖ = ρ := by rw [← dist_eq_norm]; exact mem_sphere.mp hx
      have h1 := hΨlow t ht.1 x
      have h2 := huM t ht x (sphere_subset_closedBall hx)
      have h3 : m * (‖x - y₁‖ ^ 2) ^ 2 = M₀ := by
        rw [hxρ, hmdef]
        field_simp
      linarith
    · intro t ht x hx
      exact (hut t ht x hx).sub
        (hasDerivAt_quarticBarrier_time y₁ t₀ m _ _ C x t).differentiableAt.differentiableWithinAt
    · intro t ht x hx
      exact (hux t ht x hx).sub ((contDiff_quarticBarrier y₁ t₀ m _ _ C t).contDiffAt.of_le
        (by simp))
    · exact hA
    · intro t ht x hx
      have hsplit : (fun t x => u t x - Ψ t x) = fun s y => u s y + -Ψ s y := by
        funext s y
        ring
      have hΨd : DifferentiableWithinAt ℝ (fun s => -Ψ s x) (Icc t₀ t₁) t :=
        (hasDerivAt_quarticBarrier_time y₁ t₀ m _ _ C x t).neg.differentiableAt
          |>.differentiableWithinAt
      have hΨx : ContDiffAt ℝ 2 (fun y => -Ψ t y) x :=
        ((contDiff_quarticBarrier y₁ t₀ m _ _ C t).neg.contDiffAt).of_le
          (by simp)
      rw [hsplit, cylinderOperator_add t₀ t₁ _ A drift u (fun s y => -Ψ s y) t x
        (hut t ht x hx) hΨd (hux t ht x hx) hΨx, cylinderOperator_neg]
      have hx1 : ‖x - y₁‖ ≤ 1 := by
        rw [← dist_eq_norm]
        exact (mem_ball.mp hx).le.trans hρ1
      have hge := cylinderOperator_quarticBarrier_ge ht₀₁ y₁ C hm hK A drift ht hx1
        (hAK t ht x hx) (hdK t ht x hx)
      have hτ : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1.le
      have := hsrc t ht x hx
      nlinarith
  intro t ht x hx
  linarith [hneg t ht x hx]

/-- **Quadratic decay at the initial time.** Let `ρ ≤ 1` and let `v` be continuous on
`[t₀, t₁] × B̄(y₁, ρ)` with `|v| ≤ M₀` and `v(t₀, ·) = 0`, differentiable in time and `C²` in
space in the open cylinder, where `|(∂_t - Σ A^{ij} ∂_i ∂_j - drift · ∇) v| ≤ C (t - t₀)` with
`A` positive semidefinite, `|A^{ij}| ≤ K`, `‖drift‖ ≤ K`. Then
`|v(t, y₁)| ≤ (M₀ / ρ⁴ * barrierCoeffB N K + C) (t - t₀)²` for `t ∈ [t₀, t₁]`. -/
theorem abs_le_of_quartic_barrier {t₀ t₁ ρ K M₀ C : ℝ} (ht₀₁ : t₀ < t₁) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C) (y₁ : EuclideanSpace ℝ (Fin N))
    (A : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (drift : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hA : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ, (A t x).PosSemidef)
    (hAK : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ, ∀ i j, |A t x i j| ≤ K)
    (hdK : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ, ‖drift t x‖ ≤ K)
    (hvc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) => v p.1 p.2)
      (Icc t₀ t₁ ×ˢ closedBall y₁ ρ))
    (hv0 : ∀ x ∈ closedBall y₁ ρ, v t₀ x = 0)
    (hvM : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closedBall y₁ ρ, |v t x| ≤ M₀)
    (hvt : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ,
      DifferentiableWithinAt ℝ (fun s => v s x) (Icc t₀ t₁) t)
    (hvx : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ, ContDiffAt ℝ 2 (v t) x)
    (hsrc : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ ball y₁ ρ,
      |cylinderOperator t₀ t₁ (EuclideanSpace.basisFun (Fin N) ℝ) A drift v t x| ≤
        C * (t - t₀)) :
    ∀ t ∈ Icc t₀ t₁, |v t y₁| ≤ (M₀ / ρ ^ 4 * barrierCoeffB N K + C) * (t - t₀) ^ 2 := by
  have hM₀ : 0 ≤ M₀ :=
    (abs_nonneg _).trans (hvM t₀ ⟨le_rfl, ht₀₁.le⟩ y₁ (mem_closedBall_self hρ.le))
  have hy₁ : y₁ ∈ closedBall y₁ ρ := mem_closedBall_self hρ.le
  have hval : ∀ t, quarticBarrier y₁ t₀ (M₀ / ρ ^ 4) (barrierCoeffA N K) (barrierCoeffB N K) C t
      y₁ = (M₀ / ρ ^ 4 * barrierCoeffB N K + C) * (t - t₀) ^ 2 := by
    intro t
    simp only [quarticBarrier, sub_self, norm_zero]
    ring
  have hpos := le_of_quartic_barrier_aux ht₀₁ hρ hρ1 hK hC hM₀ y₁ A drift v hA hAK hdK hvc hv0
    (fun t ht x hx => (le_abs_self _).trans (hvM t ht x hx)) hvt hvx
    (fun t ht x hx => (le_abs_self _).trans (hsrc t ht x hx))
  have hnegv := le_of_quartic_barrier_aux ht₀₁ hρ hρ1 hK hC hM₀ y₁ A drift (fun t x => -v t x)
    hA hAK hdK hvc.neg (fun x hx => by rw [hv0 x hx, neg_zero])
    (fun t ht x hx => (neg_le_abs _).trans (hvM t ht x hx)) (fun t ht x hx => (hvt t ht x hx).neg)
    (fun t ht x hx => (hvx t ht x hx).neg)
    (fun t ht x hx => by
      rw [cylinderOperator_neg]
      exact (neg_le_abs _).trans (hsrc t ht x hx))
  intro t ht
  have h1 := hpos t ht y₁ hy₁
  have h2 := hnegv t ht y₁ hy₁
  rw [hval] at h1 h2
  exact abs_le.mpr ⟨by linarith, h1⟩

end RicciFlow.Analysis.Heat.InitialRegularityLocal

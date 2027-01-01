/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.InitialRegularityLocalBarrier

/-! # Uniqueness of linear-growth solutions of the Euclidean heat equation

A classical solution `u` of `∂_t u = Δ u` on `[a, b] × ℝⁿ` (continuous on the closed slab,
differentiable in time within `[a, b]`, `C²` in space) with at most linear growth,
`|u(t, x)| ≤ C (1 + |x|)`, whose initial value is the linear function `⟪v, ·⟫`, equals
`⟪v, ·⟫` at every time (a Tychonoff-type uniqueness theorem, in the growth class needed for
splitting coordinates).

The proof is the compact-cylinder maximum principle `euclidean_cylinder_maximum_principle`
applied on large balls to `± (u - ⟪v, ·⟫) - ε (|x|² + 2 n (t - a))`: the paraboloid barrier
solves the heat equation and dominates linear growth on spheres of large radius.

## Main results

- `IsLinearGrowthHeatSolution`: the solution class.
- `cylinderOperator_paraboloidBarrier`: the paraboloid barrier is a heat solution.
- `le_zero_of_heatSubsolution_of_growth`: the maximum principle in the linear-growth class.
- `eq_inner_of_isLinearGrowthHeatSolution`: the uniqueness theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace RicciFlow.Analysis.Heat.EuclideanHeatLinearUniqueness

open RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Heat.InitialRegularityLocal

variable {n : ℕ}

/-- Classical solutions of the Euclidean heat equation `∂_t u = Δ u` on `[a, b] × ℝⁿ` with
at most linear growth. The equation is the coordinate operator `cylinderOperator` with
identity diffusion matrix and zero drift, imposed on `(a, b] × ℝⁿ`. -/
def IsLinearGrowthHeatSolution (a b : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2) (Icc a b ×ˢ univ) ∧
  (∀ t ∈ Ioc a b, ∀ x, DifferentiableWithinAt ℝ (fun s => u s x) (Icc a b) t) ∧
  (∀ t ∈ Ioc a b, ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
  (∀ t ∈ Ioc a b, ∀ x, cylinderOperator a b (EuclideanSpace.basisFun (Fin n) ℝ)
    (fun _ _ => 1) (fun _ _ => 0) u t x = 0) ∧
  ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |u t x| ≤ C * (1 + ‖x‖)

/-- The paraboloid barrier `ε (|x|² + 2 n (t - a))`. -/
def paraboloidBarrier (a ε t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ε * (‖x‖ ^ 2 + 2 * n * (t - a))

/-- The time derivative of the paraboloid barrier. -/
theorem hasDerivAt_paraboloidBarrier_time (a ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s => paraboloidBarrier a ε s x) (ε * (2 * n)) t :=
  ((((hasDerivAt_id t).sub_const a).const_mul (2 * (n : ℝ))).const_add
    (‖x‖ ^ 2)).const_mul ε |>.congr_deriv (by ring)

/-- The paraboloid barrier is smooth in space. -/
theorem contDiff_paraboloidBarrier (a ε t : ℝ) :
    ContDiff ℝ 2 (paraboloidBarrier (n := n) a ε t) := by
  unfold paraboloidBarrier
  have hq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  fun_prop

/-- The spatial differential of the paraboloid barrier. -/
theorem hasFDerivAt_paraboloidBarrier (a ε t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (paraboloidBarrier a ε t) ((2 * ε) • innerSL ℝ x) x := by
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  refine ((hq.add_const (2 * n * (t - a))).const_mul ε).congr_fderiv ?_
  ext h
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The spatial Hessian of the paraboloid barrier: `2 ε ⟪h, k⟫`. -/
theorem fderiv_fderiv_paraboloidBarrier_apply (a ε t : ℝ) (x h k : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (paraboloidBarrier a ε t)) x h k = 2 * ε * ⟪h, k⟫ := by
  have hf : fderiv ℝ (paraboloidBarrier (n := n) a ε t) =
      fun y => (2 * ε) • innerSL ℝ y :=
    funext fun y => (hasFDerivAt_paraboloidBarrier a ε t y).fderiv
  have hl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (2 * ε) • innerSL ℝ y)
      ((2 * ε) • innerSL ℝ) x :=
    ((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
      (x := x)).const_smul (2 * ε)
  rw [hf, hl.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rfl

/-- The paraboloid barrier solves the heat equation. -/
theorem cylinderOperator_paraboloidBarrier {a b : ℝ} (ε : ℝ) {t : ℝ} (ht : t ∈ Ioc a b)
    (x : EuclideanSpace ℝ (Fin n)) :
    cylinderOperator a b (EuclideanSpace.basisFun (Fin n) ℝ) (fun _ _ => 1) (fun _ _ => 0)
      (paraboloidBarrier a ε) t x = 0 := by
  have hab : a < b := ht.1.trans_le ht.2
  unfold cylinderOperator
  rw [(hasDerivAt_paraboloidBarrier_time a ε x t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab t ⟨ht.1.le, ht.2⟩)]
  simp only [fderiv_fderiv_paraboloidBarrier_apply, OrthonormalBasis.inner_eq_ite,
    Matrix.one_apply, map_zero]
  simp [Finset.sum_ite_eq]
  ring

/-- **The maximum principle in the linear-growth class.** A subsolution of the heat equation
on `[a, b] × ℝⁿ`, bounded above by `C (1 + |x|)` and nonpositive at the initial time, is
nonpositive. -/
theorem le_zero_of_heatSubsolution_of_growth {a b : ℝ} (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => w q.1 q.2) (Icc a b ×ˢ univ))
    (ht : ∀ t ∈ Ioc a b, ∀ x, DifferentiableWithinAt ℝ (fun s => w s x) (Icc a b) t)
    (hx : ∀ t ∈ Ioc a b, ∀ x, ContDiffAt ℝ 2 (w t) x)
    (hsub : ∀ t ∈ Ioc a b, ∀ x, cylinderOperator a b (EuclideanSpace.basisFun (Fin n) ℝ)
      (fun _ _ => 1) (fun _ _ => 0) w t x ≤ 0)
    {C : ℝ} (hC : ∀ t ∈ Icc a b, ∀ x, w t x ≤ C * (1 + ‖x‖))
    (h0 : ∀ x, w a x ≤ 0) : ∀ t ∈ Icc a b, ∀ x, w t x ≤ 0 := by
  intro t₀ ht₀ x₀
  by_contra hpos
  push Not at hpos
  have hba : 0 ≤ b - a := sub_nonneg.mpr (ht₀.1.trans ht₀.2)
  set M : ℝ := ‖x₀‖ ^ 2 + 2 * n * (b - a) + 1 with hM
  have hMpos : 0 < M := by positivity
  set ε : ℝ := w t₀ x₀ / (2 * M) with hε
  have hεpos : 0 < ε := by positivity
  set R : ℝ := ‖x₀‖ + 1 + 2 * |C| / ε with hR
  have hCε : 0 ≤ 2 * |C| / ε := by positivity
  have hR1 : 1 ≤ R := by
    have := norm_nonneg x₀
    linarith
  have hRpos : 0 < R := by linarith
  have hRC : C * (1 + R) ≤ ε * R ^ 2 := by
    have h1 : 2 * |C| ≤ ε * R := by
      have h2 : 2 * |C| / ε ≤ R := by
        have := norm_nonneg x₀
        linarith
      rw [div_le_iff₀ hεpos] at h2
      linarith
    have h3 : 0 ≤ |C| := abs_nonneg C
    calc C * (1 + R) ≤ |C| * (1 + R) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      _ ≤ |C| * (R + R) := mul_le_mul_of_nonneg_left (by linarith) h3
      _ = 2 * |C| * R := by ring
      _ ≤ ε * R * R := mul_le_mul_of_nonneg_right h1 hRpos.le
      _ = ε * R ^ 2 := by ring
  set Ψ := paraboloidBarrier (n := n) a ε with hΨ
  have hΨc : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) => Ψ q.1 q.2) := by
    simp only [hΨ, paraboloidBarrier]
    fun_prop
  have hΨlow : ∀ t, a ≤ t → ∀ x, ε * ‖x‖ ^ 2 ≤ Ψ t x := by
    intro t ht x
    simp only [hΨ, paraboloidBarrier]
    have : 0 ≤ ε * (2 * n * (t - a)) := by
      have : 0 ≤ t - a := sub_nonneg.mpr ht
      positivity
    nlinarith
  have hmax : ∀ t ∈ Icc a b, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      w t x - Ψ t x ≤ 0 := by
    apply euclidean_cylinder_maximum_principle 0 hRpos (fun _ _ => 1) (fun _ _ => 0)
      (fun t x => w t x - Ψ t x)
    · exact (hc.mono (prod_mono subset_rfl (subset_univ _))).sub hΨc.continuousOn
    · intro x _
      have h1 := hΨlow a le_rfl x
      have h2 : 0 ≤ ε * ‖x‖ ^ 2 := by positivity
      have h3 := h0 x
      linarith
    · intro t htt x hx
      have hxR : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
      have h1 := hΨlow t htt.1 x
      have h2 := hC t htt x
      rw [hxR] at h1 h2
      linarith
    · intro t htt x _
      exact (ht t htt x).sub
        (hasDerivAt_paraboloidBarrier_time a ε x t).differentiableAt.differentiableWithinAt
    · intro t htt x _
      exact (hx t htt x).sub (contDiff_paraboloidBarrier a ε t).contDiffAt
    · intro _ _ _ _
      exact Matrix.PosSemidef.one
    · intro t htt x _
      have hsplit : (fun t x => w t x - Ψ t x) = fun s y => w s y + -Ψ s y := by
        funext s y
        ring
      have hΨd : DifferentiableWithinAt ℝ (fun s => -Ψ s x) (Icc a b) t :=
        (hasDerivAt_paraboloidBarrier_time a ε x t).neg.differentiableAt.differentiableWithinAt
      have hΨx : ContDiffAt ℝ 2 (fun y => -Ψ t y) x :=
        (contDiff_paraboloidBarrier a ε t).neg.contDiffAt
      rw [hsplit, cylinderOperator_add a b _ _ _ w (fun s y => -Ψ s y) t x (ht t htt x) hΨd
        (hx t htt x) hΨx, cylinderOperator_neg, cylinderOperator_paraboloidBarrier ε htt]
      have := hsub t htt x
      linarith
  have hx₀ : x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [mem_closedBall_zero_iff]
    linarith
  have h1 := hmax t₀ ht₀ x₀ hx₀
  have h2 : Ψ t₀ x₀ ≤ ε * (M - 1) := by
    simp only [hΨ, paraboloidBarrier, hM]
    have : 2 * (n : ℝ) * (t₀ - a) ≤ 2 * n * (b - a) := by
      have : t₀ - a ≤ b - a := by linarith [ht₀.2]
      gcongr
    nlinarith
  have h3 : ε * M = w t₀ x₀ / 2 := by
    rw [hε]
    field_simp
  nlinarith

/-- **Uniqueness in the linear-growth class.** A linear-growth solution of the Euclidean heat
equation on `[a, b] × ℝⁿ` with initial value `⟪v, ·⟫` equals `⟪v, ·⟫` on `[a, b] × ℝⁿ`. -/
theorem eq_inner_of_isLinearGrowthHeatSolution {a b : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsLinearGrowthHeatSolution a b u)
    (v : EuclideanSpace ℝ (Fin n)) (h0 : ∀ x, u a x = ⟪v, x⟫) :
    ∀ t ∈ Icc a b, ∀ x, u t x = ⟪v, x⟫ := by
  obtain ⟨hc, ht, hx, heq, C, hC⟩ := hu
  set ℓ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun _ y => ⟪v, y⟫ with hℓ
  have hℓt : ∀ t x, DifferentiableWithinAt ℝ (fun s => ℓ s x) (Icc a b) t :=
    fun _ _ => differentiableWithinAt_const _
  have hℓx : ∀ t x, ContDiffAt ℝ 2 (ℓ t) x :=
    fun _ _ => (contDiff_const.inner ℝ contDiff_id).contDiffAt
  have hℓc : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) => ℓ q.1 q.2) := by
    simp only [hℓ]
    fun_prop
  have hℓop : ∀ t x, cylinderOperator a b (EuclideanSpace.basisFun (Fin n) ℝ)
      (fun _ _ => 1) (fun _ _ => 0) ℓ t x = 0 := by
    intro t x
    have hd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ⟪v, y⟫) = fun _ => innerSL ℝ v :=
      funext fun y => ((innerSL ℝ v).hasFDerivAt (x := y)).fderiv
    simp only [cylinderOperator, hℓ, derivWithin_fun_const, hd, fderiv_const_apply,
      zero_apply, mul_zero, Finset.sum_const_zero, map_zero, sub_zero, Pi.zero_apply]
  have hgrowth : ∀ t ∈ Icc a b, ∀ x, |u t x - ℓ t x| ≤ (C + ‖v‖) * (1 + ‖x‖) := by
    intro t htt x
    have h1 := hC t htt x
    have h2 : |ℓ t x| ≤ ‖v‖ * (1 + ‖x‖) := by
      simp only [hℓ]
      calc |⟪v, x⟫| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
        _ ≤ ‖v‖ * (1 + ‖x‖) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg v)
    calc |u t x - ℓ t x| ≤ |u t x| + |ℓ t x| := abs_sub _ _
      _ ≤ _ := by linarith
  have hupper : ∀ t ∈ Icc a b, ∀ x, u t x + -ℓ t x ≤ 0 := by
    apply le_zero_of_heatSubsolution_of_growth (fun s y => u s y + -ℓ s y)
      (hc.add (hℓc.neg.continuousOn)) (fun t htt x => (ht t htt x).add (hℓt t x).neg)
      (fun t htt x => (hx t htt x).add (hℓx t x).neg) (C := C + ‖v‖)
    · intro t htt x
      rw [cylinderOperator_add a b _ _ _ u (fun s y => -ℓ s y) t x (ht t htt x) (hℓt t x).neg
        (hx t htt x) (hℓx t x).neg, cylinderOperator_neg, heq t htt x, hℓop]
      norm_num
    · intro t htt x
      have := hgrowth t htt x
      have := le_abs_self (u t x - ℓ t x)
      linarith
    · intro x
      simp only [hℓ, h0 x]
      norm_num
  have hlower : ∀ t ∈ Icc a b, ∀ x, -u t x + ℓ t x ≤ 0 := by
    apply le_zero_of_heatSubsolution_of_growth (fun s y => -u s y + ℓ s y)
      (hc.neg.add hℓc.continuousOn) (fun t htt x => (ht t htt x).neg.add (hℓt t x))
      (fun t htt x => (hx t htt x).neg.add (hℓx t x)) (C := C + ‖v‖)
    · intro t htt x
      rw [cylinderOperator_add a b _ _ _ (fun s y => -u s y) ℓ t x (ht t htt x).neg (hℓt t x)
        (hx t htt x).neg (hℓx t x), cylinderOperator_neg, heq t htt x, hℓop]
      norm_num
    · intro t htt x
      have := hgrowth t htt x
      have := neg_abs_le (u t x - ℓ t x)
      linarith
    · intro x
      simp only [hℓ, h0 x]
      norm_num
  intro t htt x
  have h1 := hupper t htt x
  have h2 := hlower t htt x
  have h3 : ℓ t x = ⟪v, x⟫ := rfl
  linarith

end RicciFlow.Analysis.Heat.EuclideanHeatLinearUniqueness

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PowerComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.PolynomialBarrier

/-! # Squared-norm curvature pinching by an elliptic barrier

The strictly favorable zeroth-order term in the deviation equation absorbs the
mixed Bochner term from differentiating the squared potential and the source
linear in the tensor. The exterior comparison then bounds its weighted square.
-/

noncomputable section
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E₄) (H := E₄) (I := I₄) (M := M) ∞

private theorem absorb_gradient_cross {r G Q X : ℝ} (hG : 0 ≤ G) (hQ : 0 ≤ Q)
    (hX : X ^ 2 ≤ 4 * G * Q) : -8 * Q ≤ 2 * r ^ 2 * G + 4 * r * X := by
  rcases eq_or_lt_of_le hQ with hz | hp
  · subst Q
    have hzero : X = 0 := by nlinarith [sq_nonneg X]
    simp only [hzero, mul_zero, add_zero]
    positivity
  · apply le_of_mul_le_mul_right (a := Q) _ hp
    nlinarith only [sq_nonneg (r * X + 4 * Q), mul_le_mul_of_nonneg_left hX (sq_nonneg r)]

private theorem absorb_source {r δ B q a : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hq : 0 ≤ q) :
    2 * B * r^(-a) * √q ≤ δ*r*q + B^2/δ * r^(-1-2*a) := by
  have hp : r * r^(-1-2*a) = (r^(-a))^2 := by
    rw [← Real.rpow_mul_natCast hr.le, mul_comm r, ← Real.rpow_add_one hr.ne']
    congr 1; push_cast; ring
  apply (mul_le_mul_iff_left₀ (mul_pos hδ hr)).mp
  have hq' := Real.sq_sqrt hq
  have hb := sq_nonneg (δ*r*√q-B*r^(-a))
  have hB : δ * (B^2 / δ) = B^2 := by field_simp
  nlinarith only [hb, congrArg ((δ*r)^2 * ·) hq', congrArg (B^2 * ·) hp,
    congrArg (r*r^(-1-2*a) * ·) hB]

/-- A pointwise lower Ricci-deviation reaction estimate implies an elliptic
inequality for the true squared norm multiplied by the squared potential. -/
theorem PositiveSolitonChart.weighted_square_of_coercive_reaction (hs : PositiveSolitonChart g f)
    (T : Field 2) (x : M) {δ B K a : ℝ} (hδ : 0 < δ) (hr : 0 < f x) (hlarge : 8 ≤ δ * f x)
    (hreact :
      let r := f x
      let q := normSq0S g x 2 (T x)
      let D := inner0S g x 2 (weightedRoughLaplacian0S g (-f) T x) (T x)
      (-(2 - 2 * δ) * r * q - 2 * B * r ^ (-a) * √q - K * r ^ (-1 - 2 * a) ≤
        2 * r ^ 2 * D)) :
    -(K + B ^ 2 / δ) * (f x) ^ (-1 - 2 * a) ≤
      weightedLaplacian g (-f) (f ^ 2 * tensorSquare g T) x := by
  let r := f x
  let q := tensorSquare g T
  let G := normSq0S g x 3 (covStep g 2 T x)
  let X := g.inner x (gradFun g f x) (gradFun g q x)
  let D := inner0S g x 2 (weightedRoughLaplacian0S g (-f) T x) (T x)
  have hQ : 0 ≤ q x := normSq0S_nonneg g x 2 _
  have hG : 0 ≤ G := normSq0S_nonneg g x 3 _
  have hγ : 0 ≤ 1 - metricScalarAt g x := by
    linarith only [hs.hamilton x, metric_inner_self_nonneg g x (gradFun g f x)]
  have hX : X ^ 2 ≤ 4 * G * q x := by
    have hC := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x
      (gradFun g f x) (gradFun g q x)
    have h1 : g.inner x (gradFun g f x) (gradFun g f x) ≤ 1 := by
      linarith only [hs.hamilton x, hs.scalar_pos x]
    exact hC.trans ((mul_le_of_le_one_left (metric_inner_self_nonneg _ _ _) h1).trans
      (grad_tensorSquare_sq_le g T x))
  have hcross := absorb_gradient_cross (r := r) hG hQ hX
  have hsrc := absorb_source (a := a) (B := B) hr hδ hQ
  have hBochner := weightedLaplacian_normSq0S g (-f) T x
  change weightedLaplacian g (-f) q x = 2*D + 2*G at hBochner
  have he := hs.weightedLaplacian_pow_mul 0 q x
  simp only [Nat.cast_zero, zero_add, pow_zero, one_mul] at he
  change -(K + B^2/δ)*r^(-1-2*a) ≤ weightedLaplacian g (-f) (f^2*q) x
  rw [he, hBochner]
  change _ ≤ r^2 * (2*D + 2*G) + q x * (2*r + 2*1*(1-metricScalarAt g x)) + 2*2*r*X
  change -(2-2*δ)*r*q x-2*B*r^(-a)*√(q x)-K*r^(-1-2*a) ≤ 2*r^2*D at hreact
  change 2*B*r^(-a)*√(q x) ≤ δ*r*q x+B^2/δ*r^(-1-2*a) at hsrc
  change 8 ≤ δ*r at hlarge
  nlinarith only [hreact, hcross, hsrc, mul_le_mul_of_nonneg_right hlarge hQ, mul_nonneg hQ hγ]

/-- The coercive reaction estimate yields the power gain in the true tensor norm
by exterior comparison. Only the initial limit of its height-normalized size is
needed at infinity. -/
theorem PositiveSolitonChart.pinching_decay_of_reaction (hs : PositiveSolitonChart g f)
    (T : Field 2) {s₀ : ℝ}
    (hf : ∀ s : ℝ, s₀ < s → ∀ t : ℝ, IsCompact {x : M | s ≤ f x ∧ f x ≤ t}) {δ B K a : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (ha : 0 < a)
    (hlim : Tendsto (fun x => f x ^ 2 * normSq0S g x 2 (T x)) (comap (f : M → ℝ) atTop) (𝓝 0))
    (hreact : ∀ᶠ x : M in comap (f : M → ℝ) atTop,
      let r := f x
      let q := normSq0S g x 2 (T x)
      let D := inner0S g x 2 (weightedRoughLaplacian0S g (-f) T x) (T x)
      (-(2 - 2 * δ) * r * q - 2 * B * r ^ (-a) * √q - K * r ^ (-1 - 2 * a) ≤
        2 * r ^ 2 * D)) :
    ∃ J ≥ 0, ∀ᶠ x : M in comap (f : M → ℝ) atTop,
      √(normSq0S g x 2 (T x)) ≤ J * (f x) ^ (-1 - a) := by
  let b := 2 * (1 + 2 * a)
  let p := 1 + 2 * a
  let F := f ^ 2 * tensorSquare g T
  have hp : 0 < p := by dsimp only [p]; linarith
  have hb : 0 < b := by dsimp only [b]; positivity
  have he : 0 < 2 * a := by positivity
  let L := K + B^2/δ
  have hL : 0 ≤ L := add_nonneg hK (div_nonneg (sq_nonneg B) hδ.le)
  obtain ⟨U, hU⟩ := eventually_atTop.mp (eventually_comap.mp hreact)
  let S := max (max U (s₀ + 1)) (max b (8/δ))
  have hUs : U ≤ S := (le_max_left ..).trans (le_max_left ..)
  have hs₀ : s₀ < S := (lt_add_one s₀).trans_le ((le_max_right ..).trans (le_max_left ..))
  have hSb : b ≤ S := (le_max_left ..).trans (le_max_right ..)
  have hSδ : 8/δ ≤ S := (le_max_right ..).trans (le_max_right ..)
  have hF (x) (hx : S < f x) :
      -(L * 2^p) * (b+f x)^(-(2*a)-1) ≤ weightedLaplacian g (-f) F x := by
    let r := f x
    have hr : 0 < r := hb.trans (hSb.trans_lt hx)
    have hbr : b ≤ r := hSb.trans hx.le
    have hlarge : 8 ≤ δ * r := by
      rw [mul_comm]
      exact (div_le_iff₀ hδ).mp (hSδ.trans hx.le)
    have h := hs.weighted_square_of_coercive_reaction T x hδ hr hlarge
      (hU (f x) (hUs.trans hx.le) x rfl)
    change -L * r^(-1-2*a) ≤ _ at h
    refine le_trans ?_ h
    have hcmp : (2*r)^(-p) ≤ (b+r)^(-p) := Real.rpow_le_rpow_of_nonpos
      (add_pos hb hr) (by linarith) (neg_nonpos.mpr hp.le)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le] at hcmp
    have h₁ := mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤ (2 : ℝ)^p)
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
      Real.rpow_zero, one_mul] at h₁
    change -(L * 2^p) * (b+r)^(-(2*a)-1) ≤ -L * r^(-1-2*a)
    rw [show -(2*a)-1 = -p by dsimp only [p]; ring,
      show -1-2*a = -p by dsimp only [p]; ring]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hL]
  obtain ⟨J, hJ, hbound⟩ := hs.exterior_power_comparison F he (le_refl b)
    (hb.le.trans hSb) (hf S hs₀) hlim hF
  refine ⟨√J, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop S)] with x hx
  let r := f x
  let q := normSq0S g x 2 (T x)
  have hq : 0 ≤ q := normSq0S_nonneg _ _ _ _
  have hr : 0 < r := hb.trans_le (hSb.trans hx)
  have hbnd := hbound x hx
  change r^2*q ≤ J * (b+r)^(-(2*a)) at hbnd
  have hbnd' := hbnd.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr (by linarith : r ≤ b+r) (neg_nonpos.mpr he.le)) hJ.le)
  change √q ≤ √J * r^(-1-a)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr.le _))
  rw [Real.sq_sqrt hq, mul_pow, Real.sq_sqrt hJ.le]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  calc
    r^2*q ≤ _ := hbnd'
    _ = r^2 * (J * (r^(-1-a))^2) := by
      rw [← Real.rpow_mul_natCast hr.le, mul_left_comm, ← Real.rpow_natCast r 2,
        ← Real.rpow_add hr]
      congr 2
      push_cast
      ring

end BryantBlueprint

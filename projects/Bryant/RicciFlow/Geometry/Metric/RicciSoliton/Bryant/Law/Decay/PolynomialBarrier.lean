/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.BochnerEstimate
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.Kato
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Polynomial weights for the steady tensor stability equation

Law's Lemma 3.7 uses drift-subharmonicity of `f^N |h|²` for large fixed
`N` on a sufficiently distant exterior. Its analytic ingredients are the
tensor Bochner identity, Kato's inequality and the bound `f |Rm| ≤ K`.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "TwoField" =>
  Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) (n := ∞) 2

/-- Product rule with the differentiated powers factored out, including at `f = 0`. -/
theorem SteadySolitonEquations.weightedLaplacian_pow_mul (h : SteadySolitonEquations g f)
    (n : ℕ) (q : C^∞⟮I₄, M; ℝ⟯) (x : M) :
    weightedLaplacian g (-f) (f ^ (n + 2) * q) x =
      f x ^ n * (f x ^ 2 * weightedLaplacian g (-f) q x +
        q x * (((n : ℝ) + 2) * f x + ((n : ℝ) + 2) * ((n : ℝ) + 1) * (1 - metricScalarAt g x)) +
        2 * ((n : ℝ) + 2) * f x * g.inner x (gradFun g f x) (gradFun g q x)) := by
  let φ := fun s : ℝ => s ^ (n + 2)
  have hd : deriv φ = fun s => ((n : ℝ) + 2) * s ^ (n + 1) := by
    funext s
    simp [φ]
  have hdd (s : ℝ) : deriv (deriv φ) s = ((n : ℝ) + 2) * ((n : ℝ) + 1) * s ^ n := by
    rw [hd]
    simp [mul_assoc]
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.pow _
  have hp := h.weightedLaplacian_profile hφ x
  rw [hdd, hd] at hp
  change weightedLaplacian g (-f) (f ^ (n + 2)) x = _ at hp
  have hg := gradFun_comp g (hφ.differentiable (by simp) (f x))
    (f.contMDiff.mdifferentiable (by simp) x)
  rw [hd] at hg
  change gradFun g ((f ^ (n + 2) : C^∞⟮I₄, M; ℝ⟯) : M → ℝ) x = _ at hg
  rw [weightedLaplacian_mul, hp, hg]
  rw [show (f ^ (n + 2)) x = f x ^ (n + 2) from rfl]
  simp only [map_smul, smul_apply, smul_eq_mul, pow_succ]
  ring

private theorem absorb_cross {r a q N X : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hX : X ^ 2 ≤ 4 * a * q) : 0 ≤ 2 * r ^ 2 * a + 2 * N * r * X + 2 * N ^ 2 * q := by
  rcases eq_or_lt_of_le hq with hz | hp
  · subst q
    have : X = 0 := by nlinarith [sq_nonneg X]
    simp only [this, mul_zero, add_zero]
    positivity
  · apply nonneg_of_mul_nonneg_left (b := q) _ hp
    nlinarith only [sq_nonneg (r * X + 2 * N * q),
      mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hX)]

/-- Every sufficiently large fixed power of the outward potential gives an
exterior subharmonic product. Both gain and loss constants are explicit. -/
theorem PositiveSolitonChart.weighted_tensorSquare_subharmonic (hs : PositiveSolitonChart g f)
    {h : TwoField} (hh : SteadyStabilityEquation g (-f) h) (n : ℕ) (x : M) {K : ℝ}
    (hR : f x * Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ K)
    (hN : 1024 * K + 1 ≤ (n : ℝ) + 2) (hr : 2 * ((n : ℝ) + 2) ^ 2 ≤ f x) :
    0 ≤ weightedLaplacian g (-f) (f ^ (n + 2) * tensorSquare g h) x := by
  let q := tensorSquare g h
  let r := f x
  let R := Real.sqrt (normSq0S g x 4 (metricRm04At g x))
  let a := normSq0S g x 3 (covStep g 2 h x)
  let T := inner0S g x 2 (weightedRoughLaplacian0S g (-f) h x) (h x)
  let X := g.inner x (gradFun g f x) (gradFun g q x)
  let N := (n : ℝ) + 2
  have hq : 0 ≤ q x := normSq0S_nonneg g x 2 (h x)
  have ha : 0 ≤ a := normSq0S_nonneg g x 3 _
  have hr₀ : 0 ≤ r := hs.potential_nonneg x
  have hX : X ^ 2 ≤ 4 * a * q x := by
    have h₁ := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x
      (gradFun g f x) (gradFun g q x)
    have h₂ := grad_tensorSquare_sq_le g h x
    have hf : g.inner x (gradFun g f x) (gradFun g f x) ≤ 1 := by
      linarith [hs.hamilton x, hs.scalar_pos x]
    exact h₁.trans ((mul_le_of_le_one_left (metric_inner_self_nonneg _ _ _) hf).trans h₂)
  have hT : -(512 * R * q x) ≤ T := (abs_le.mp (hh.abs_rough_inner_le x)).1
  have hcurv : -(1024 * K * r * q x) ≤ 2 * r ^ 2 * T := by
    have H := mul_le_mul_of_nonneg_left hT (sq_nonneg r)
    change r * R ≤ K at hR
    nlinarith only [H, mul_le_mul_of_nonneg_right hR (mul_nonneg hr₀ hq)]
  have hg : 0 ≤ 1 - metricScalarAt g x := by
    linarith [hs.hamilton x, metric_inner_self_nonneg g x (gradFun g f x)]
  have hessian : 0 ≤ q x * (N * ((n : ℝ) + 1) * (1 - metricScalarAt g x)) := by
    dsimp only [N]
    positivity
  have hsum := absorb_cross (r := r) (N := N) ha hq hX
  have hb := weightedLaplacian_normSq0S g (-f) h x
  change weightedLaplacian g (-f) q x = 2 * T + 2 * a at hb
  rw [hs.weightedLaplacian_pow_mul]
  apply mul_nonneg (pow_nonneg hr₀ _)
  change 0 ≤ r ^ 2 * weightedLaplacian g (-f) q x +
    q x * (N * r + N * ((n : ℝ) + 1) * (1 - metricScalarAt g x)) + 2 * N * r * X
  rw [hb]
  change 1024 * K + 1 ≤ N at hN
  change 2 * N ^ 2 ≤ r at hr
  nlinarith only [hcurv, hessian, hsum, mul_le_mul_of_nonneg_right hN (mul_nonneg hr₀ hq),
    mul_le_mul_of_nonneg_right hr hq]

end BryantBlueprint

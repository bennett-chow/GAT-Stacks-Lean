/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarTailWeight
import DifferentialGeometry.Geometry.Operator.WeightedLaplacian
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Intrinsic differential calculus of the scalar tail cutoff

Source: `VolumeDichotomy02.tex`, §3, proof of `lem:tail`, the chain rule
for `S(1+f)^(-1/2)`. All operators below are the genuine operators for g.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem tail_ratio_gradient_fraction_bound {L S U W A : ℝ}
    (hL : 1 ≤ L) (hS : L ≤ S) (hS' : S ≤ 2 * L) (hA : 0 ≤ A)
    (hU : U ≤ A * S * Real.sqrt S) (hW0 : 0 ≤ W) (hW : W ≤ L) :
    U / L + S / (2 * L ^ 3) * W ≤ (2 * A + 1) * Real.sqrt S := by
  have hLp : 0 < L := by linarith
  have hSp : 0 < S := by linarith
  have hroot0 := Real.sqrt_nonneg S
  have hroot1 : 1 ≤ Real.sqrt S := Real.le_sqrt_of_sq_le (by nlinarith)
  have hb1 : U / L ≤ 2 * A * Real.sqrt S := by
    apply (div_le_iff₀ hLp).2
    have hh := mul_le_mul_of_nonneg_right hS' (mul_nonneg hA hroot0)
    nlinarith
  have hb2 : S / (2 * L ^ 3) * W ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * L ^ 3)]
    have hh := mul_le_mul hS' hW hW0 (by positivity : 0 ≤ 2 * L)
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg L)]
  nlinarith

private theorem tail_ratio_laplacian_fraction_bound {L S D F G J A B : ℝ}
    (hL : 1 ≤ L) (hS : L ≤ S) (hS' : S ≤ 2 * L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : D ≤ B * S ^ 2) (hF : F ≤ 2 * L ^ 2) (hG : G ≤ L ^ 2)
    (hJ : J ≤ (A * S * Real.sqrt S) * L) :
    D / L + S / (2 * L ^ 3) * F +
      3 * S / (4 * L ^ 5) * G + J / L ^ 3 ≤ (2 * B + 2 * A + 2) * S := by
  have hLp : 0 < L := by linarith
  have hSp : 0 < S := by linarith
  have hS0 := hSp.le
  have hb1 : D / L ≤ 2 * B * S := by
    apply (div_le_iff₀ hLp).2
    have hh := mul_le_mul_of_nonneg_right hS' (mul_nonneg hB hS0)
    nlinarith
  have hb2 : S / (2 * L ^ 3) * F ≤ S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * L ^ 3)]
    have hh := mul_le_mul_of_nonneg_left hF hS0
    have hLL : L ^ 2 ≤ L ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg L)]
    nlinarith [mul_le_mul_of_nonneg_left hLL hS0]
  have hb3 : 3 * S / (4 * L ^ 5) * G ≤ S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * L ^ 5)]
    have hh := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 3 * S)
    have hLL : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL (by omega : 2 ≤ 5)
    nlinarith [mul_le_mul_of_nonneg_left hLL hS0]
  have hb4 : J / L ^ 3 ≤ 2 * A * S := by
    apply (div_le_iff₀ (by positivity : 0 < L ^ 3)).2
    have hrootS : Real.sqrt S ≤ S := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
    have hLL : L ≤ L ^ 2 := by nlinarith
    have hrootL : Real.sqrt S ≤ 2 * L ^ 2 := hrootS.trans (hS'.trans (by nlinarith))
    have hh := mul_le_mul_of_nonneg_left hrootL (by positivity : 0 ≤ A * S * L)
    nlinarith
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The normalized scalar variable, with V later specialized to 1+f. -/
def scalarTailRatio (S V : C^∞⟮I, M; ℝ⟯) (hV : ∀ x, 0 < V x) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => S x * V x ^ (-(1 / 2 : ℝ)), S.contMDiff.mul (fun x =>
    (Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2 : ℝ)) (hV x).ne').comp_contMDiffAt
      (V.contMDiff x))⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
theorem scalarTailRatio_eq_div_sqrt (S V : C^∞⟮I, M; ℝ⟯)
    (hV : ∀ x, 0 < V x) (x : M) :
    scalarTailRatio S V hV x = S x / Real.sqrt (V x) := by
  change S x * V x ^ (-(1 / 2 : ℝ)) = _
  rw [Real.rpow_neg (hV x).le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

omit [I.Boundaryless] [T2Space M] in
/-- Exact metric-gradient formula, including the mixed potential term. -/
theorem gradient_scalarTailRatio (g : SmoothRiemannianMetric I M)
    (S V : C^∞⟮I, M; ℝ⟯) (hV : ∀ x, 0 < V x) (x : M) :
    gradientFun g (scalarTailRatio S V hV) x =
      V x ^ (-(1 / 2 : ℝ)) • gradientFun g S x +
        (-(1 / 2 : ℝ) * S x * V x ^ (-(3 / 2 : ℝ))) • gradientFun g V x := by
  change gradientFun g (fun y => S y * V y ^ (-(1 / 2 : ℝ))) x = _
  have hp : ContMDiff I 𝓘(ℝ) ∞ (fun y => V y ^ (-(1 / 2 : ℝ))) := fun y =>
    (Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2 : ℝ)) (hV y).ne').comp_contMDiffAt
      (V.contMDiff y)
  rw [gradientFun_mul g (S.contMDiff.mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp))]
  rw [gradientFun_rpow g _ (V.contMDiff.mdifferentiableAt (by simp)) (hV x)]
  norm_num
  module

/-- Exact weighted-Laplacian formula for the same normalized variable. -/
theorem weightedLaplacian_scalarTailRatio (g : SmoothRiemannianMetric I M)
    (f S V : C^∞⟮I, M; ℝ⟯) (hV : ∀ x, 0 < V x) (x : M) :
    weightedLaplacian g f (scalarTailRatio S V hV) x =
      V x ^ (-(1 / 2 : ℝ)) * weightedLaplacian g f S x -
        (S x * V x ^ (-(3 / 2 : ℝ)) / 2) * weightedLaplacian g f V x +
        (3 * S x * V x ^ (-(5 / 2 : ℝ)) / 4) * normGradSqFun g V x -
        V x ^ (-(3 / 2 : ℝ)) *
          g.inner x (gradientFun g S x) (gradientFun g V x) := by
  have hw := weightedLaplacian_mul_rpow g f S V (-(1 / 2 : ℝ)) hV x
  convert hw using 1
  · rfl
  · simp only [normGradSqFun_def, Connection.gradient_eq_gradFun]
    norm_num
    ring

/-- Smooth scalar chain rule for the actual drift Laplacian. -/
theorem weightedLaplacian_smooth_scalar_comp (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : M) :
    let v : C^∞⟮I, M; ℝ⟯ := ⟨fun y => ψ (u y), hψ.contMDiff.comp u.contMDiff⟩
    weightedLaplacian g f v x = deriv ψ (u x) * weightedLaplacian g f u x +
      deriv (deriv ψ) (u x) * normGradSqFun g u x := by
  let v : C^∞⟮I, M; ℝ⟯ := ⟨fun y => ψ (u y), hψ.contMDiff.comp u.contMDiff⟩
  have hdiff := hψ.differentiable (by simp)
  have hdiff' := (contDiff_infty_iff_deriv.mp hψ).2.differentiable (by simp)
  have hlap := laplacian_comp (LeviCivita g) g hdiff (hdiff' (u x))
    (u.contMDiff.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g (u.contMDiff x)).mdifferentiableAt (by simp))
  have hgrad := gradientFun_comp g (hdiff (u x))
    (u.contMDiff.mdifferentiableAt (by simp))
  change weightedLaplacian g f v x = _
  rw [weightedLaplacian_apply, weightedLaplacian_apply]
  have hvBridge : laplacian (LeviCivita g) g (v : M → ℝ) x = ΔG g v x :=
    laplacian_levi_eq g v.contMDiff x
  have huBridge : laplacian (LeviCivita g) g (u : M → ℝ) x = ΔG g u x :=
    laplacian_levi_eq g u.contMDiff x
  rw [← hvBridge, ← huBridge]
  change laplacian (LeviCivita g) g (fun y => ψ (u y)) x -
    g.inner x (gradientFun g f x) (gradientFun g (fun y => ψ (u y)) x) = _
  rw [hlap, hgrad]
  simp only [map_smul, smul_eq_mul, normGradSqFun_def, Connection.gradient_eq_gradFun]
  ring

private theorem rpow_neg_half_nat {v : ℝ} (hv : 0 < v) (n : ℕ) :
    v ^ (-(n : ℝ) / 2) = 1 / Real.sqrt v ^ n := by
  calc
    _ = v ^ ((-(1 / 2 : ℝ)) * n) := by congr 1; ring
    _ = (v ^ (-(1 / 2 : ℝ))) ^ n := Real.rpow_mul_natCast hv.le _ _
    _ = _ := by rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow, inv_pow, one_div]

omit [I.Boundaryless] [T2Space M] in
/-- Intrinsic first derivative estimate on the scalar transition. The
inputs are scalar/potential gradient estimates, not a ratio estimate. -/
theorem gradient_scalarTailRatio_transition_bound (g : SmoothRiemannianMetric I M)
    (S V : C^∞⟮I, M; ℝ⟯) (hV : ∀ x, 0 < V x) (x : M) {A : ℝ} (hA : 0 ≤ A)
    (hV1 : 1 ≤ V x) (hlo : Real.sqrt (V x) ≤ S x)
    (hhi : S x ≤ 2 * Real.sqrt (V x))
    (hSgrad : Real.sqrt (normGradSqFun g S x) ≤ A * S x * Real.sqrt (S x))
    (hVgrad : normGradSqFun g V x ≤ V x) :
    Real.sqrt (normGradSqFun g (scalarTailRatio S V hV) x) ≤
      (2 * A + 1) * Real.sqrt (S x) := by
  let L := Real.sqrt (V x)
  have hL : 1 ≤ L := Real.le_sqrt_of_sq_le (by simpa using hV1)
  have hLp : 0 < L := by linarith
  have hS0 : 0 ≤ S x := (by positivity : 0 ≤ L).trans hlo
  have hvgrad : Real.sqrt (normGradSqFun g V x) ≤ L := Real.sqrt_le_sqrt hVgrad
  have hhalf : V x ^ (-(1 / 2 : ℝ)) = 1 / L := by
    convert rpow_neg_half_nat (hV x) 1 using 1 <;> norm_num [L]
  have hthree : V x ^ (-(3 / 2 : ℝ)) = 1 / L ^ 3 := by
    convert rpow_neg_half_nat (hV x) 3 using 1
    norm_num [L]
  have hg : gradientFun g (scalarTailRatio S V hV) x =
      (1 / L) • gradientFun g S x + (-(S x / (2 * L ^ 3))) • gradientFun g V x := by
    rw [gradient_scalarTailRatio, hhalf, hthree]
    simp only [div_eq_mul_inv, mul_inv]
    module
  have hb : Real.sqrt (normGradSqFun g (scalarTailRatio S V hV) x) ≤
      Real.sqrt (normGradSqFun g S x) / L +
        S x / (2 * L ^ 3) * Real.sqrt (normGradSqFun g V x) := by
    change Real.sqrt (g.inner x (gradientFun g (scalarTailRatio S V hV) x)
      (gradientFun g (scalarTailRatio S V hV) x)) ≤ _
    rw [hg]
    apply (Riemannian.sqrt_inner_add_le g x _ _).trans_eq
    rw [Riemannian.sqrt_inner_smul, Riemannian.sqrt_inner_smul,
      abs_of_pos (one_div_pos.mpr hLp), abs_neg, abs_of_nonneg (by positivity)]
    simp only [normGradSqFun_def, Connection.gradient_eq_gradFun]
    ring
  exact hb.trans (tail_ratio_gradient_fraction_bound hL hlo hhi hA hSgrad
    (Real.sqrt_nonneg _) hvgrad)

/-- Intrinsic drift-Laplacian estimate on the scalar transition. It only
uses the scalar derivative estimates and the potential gradient/drift
bounds available on a normalized shrinker. -/
theorem weightedLaplacian_scalarTailRatio_transition_bound (g : SmoothRiemannianMetric I M)
    (f S V : C^∞⟮I, M; ℝ⟯) (hV : ∀ x, 0 < V x) (x : M) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hV1 : 1 ≤ V x)
    (hlo : Real.sqrt (V x) ≤ S x) (hhi : S x ≤ 2 * Real.sqrt (V x))
    (hSgrad : Real.sqrt (normGradSqFun g S x) ≤ A * S x * Real.sqrt (S x))
    (hSlap : |weightedLaplacian g f S x| ≤ B * S x ^ 2)
    (hVgrad : normGradSqFun g V x ≤ V x)
    (hVlap : |weightedLaplacian g f V x| ≤ 2 * V x) :
    |weightedLaplacian g f (scalarTailRatio S V hV) x| ≤
      (2 * B + 2 * A + 2) * S x := by
  let L := Real.sqrt (V x)
  have hL : 1 ≤ L := Real.le_sqrt_of_sq_le (by simpa using hV1)
  have hLp : 0 < L := by linarith
  have hS0 : 0 ≤ S x := (by positivity : 0 ≤ L).trans hlo
  have hLsq : L ^ 2 = V x := Real.sq_sqrt (hV x).le
  have hvgrad : Real.sqrt (normGradSqFun g V x) ≤ L := Real.sqrt_le_sqrt hVgrad
  have hinner : |g.inner x (gradientFun g S x) (gradientFun g V x)| ≤
      (A * S x * Real.sqrt (S x)) * L := by
    exact (Riemannian.abs_inner_le_sqrt_mul_sqrt g x _ _).trans
      (mul_le_mul hSgrad hvgrad (Real.sqrt_nonneg _) (by positivity))
  have hhalf : V x ^ (-(1 / 2 : ℝ)) = 1 / L := by
    convert rpow_neg_half_nat (hV x) 1 using 1 <;> norm_num [L]
  have hthree : V x ^ (-(3 / 2 : ℝ)) = 1 / L ^ 3 := by
    convert rpow_neg_half_nat (hV x) 3 using 1
    norm_num [L]
  have hfive : V x ^ (-(5 / 2 : ℝ)) = 1 / L ^ 5 := by
    convert rpow_neg_half_nat (hV x) 5 using 1
    norm_num [L]
  have heq : weightedLaplacian g f (scalarTailRatio S V hV) x =
      weightedLaplacian g f S x / L -
        S x / (2 * L ^ 3) * weightedLaplacian g f V x +
        3 * S x / (4 * L ^ 5) * normGradSqFun g V x -
        g.inner x (gradientFun g S x) (gradientFun g V x) / L ^ 3 := by
    rw [weightedLaplacian_scalarTailRatio, hhalf, hthree, hfive]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hb : |weightedLaplacian g f (scalarTailRatio S V hV) x| ≤
      |weightedLaplacian g f S x| / L +
        S x / (2 * L ^ 3) * |weightedLaplacian g f V x| +
        3 * S x / (4 * L ^ 5) * normGradSqFun g V x +
        |g.inner x (gradientFun g S x) (gradientFun g V x)| / L ^ 3 := by
    rw [heq]
    have h₁ := abs_sub (weightedLaplacian g f S x / L -
      S x / (2 * L ^ 3) * weightedLaplacian g f V x +
      3 * S x / (4 * L ^ 5) * normGradSqFun g V x)
      (g.inner x (gradientFun g S x) (gradientFun g V x) / L ^ 3)
    have h₂ := abs_add_le (weightedLaplacian g f S x / L -
      S x / (2 * L ^ 3) * weightedLaplacian g f V x)
      (3 * S x / (4 * L ^ 5) * normGradSqFun g V x)
    have h₃ := abs_sub (weightedLaplacian g f S x / L)
      (S x / (2 * L ^ 3) * weightedLaplacian g f V x)
    simp only [abs_mul, abs_div, abs_of_pos hLp, abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ S x / (2 * L ^ 3)),
      abs_of_nonneg (by positivity : 0 ≤ 3 * S x / (4 * L ^ 5)),
      abs_of_nonneg (normGradSqFun_nonneg g V x)] at h₁ h₂ h₃
    linarith
  apply hb.trans
  exact tail_ratio_laplacian_fraction_bound hL hlo hhi hA hB hSlap
    (by simpa [hLsq] using hVlap) (by simpa [hLsq] using hVgrad) hinner

/-- The fixed smooth cutoff evaluated on the actual normalized scalar. -/
def scalarTailCutoffMap (S V : C^∞⟮I, M; ℝ⟯) (hV : ∀ x, 0 < V x) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => scalarTailCutoff (scalarTailRatio S V hV x),
    contDiff_scalarTailCutoff.contMDiff.comp (scalarTailRatio S V hV).contMDiff⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
theorem scalarTailCutoffMap_eq (S V : C^∞⟮I, M; ℝ⟯) (hV : ∀ x, 0 < V x) (x : M) :
    scalarTailCutoffMap S V hV x = scalarTailCutoff (S x / Real.sqrt (V x)) := by
  change scalarTailCutoff (scalarTailRatio S V hV x) = _
  rw [scalarTailRatio_eq_div_sqrt]

/-- One constant controls both actual cutoff derivatives throughout the
transition. Its only analytic inputs are the scalar derivative estimates
and the potential gradient/drift estimates; no cutoff estimate is assumed. -/
theorem scalarTailCutoff_transition_bounds (g : SmoothRiemannianMetric I M)
    (f S V : C^∞⟮I, M; ℝ⟯) (hV : ∀ x, 0 < V x) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : M,
      1 ≤ V x → Real.sqrt (V x) ≤ S x → S x ≤ 2 * Real.sqrt (V x) →
      Real.sqrt (normGradSqFun g S x) ≤ A * S x * Real.sqrt (S x) →
      |weightedLaplacian g f S x| ≤ B * S x ^ 2 →
      normGradSqFun g V x ≤ V x → |weightedLaplacian g f V x| ≤ 2 * V x →
      Real.sqrt (normGradSqFun g (scalarTailCutoffMap S V hV) x) ≤ K * Real.sqrt (S x) ∧
      |weightedLaplacian g f (scalarTailCutoffMap S V hV) x| ≤ K * S x := by
  obtain ⟨C, hC, hder⟩ := scalarTailCutoff_derivatives_bounded
  let D := 2 * A + 1
  let B' := 2 * B + 2 * A + 2
  let K := 1 + C * D + C * (B' + D ^ 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hB' : 0 < B' := by dsimp [B']; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hKD : C * D ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg hC (by positivity : 0 ≤ B' + D ^ 2)]
  have hKB : C * (B' + D ^ 2) ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg hC hD.le]
  refine ⟨K, hK, ?_⟩
  intro x hv1 hlo hhi hSgrad hSlap hVgrad hVlap
  let q := scalarTailRatio S V hV
  have hqgrad := gradient_scalarTailRatio_transition_bound g S V hV x hA hv1 hlo hhi
    hSgrad hVgrad
  have hqlap := weightedLaplacian_scalarTailRatio_transition_bound g f S V hV x hA hB
    hv1 hlo hhi hSgrad hSlap hVgrad hVlap
  have hS0 : 0 ≤ S x := (Real.sqrt_nonneg _).trans hlo
  have hq0 := normGradSqFun_nonneg g q x
  have hqgradSq : normGradSqFun g q x ≤ D ^ 2 * S x := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hqgrad 2
    change Real.sqrt (normGradSqFun g q x) ^ 2 ≤ (D * Real.sqrt (S x)) ^ 2 at hh
    rw [Real.sq_sqrt hq0, mul_pow, Real.sq_sqrt hS0] at hh
    exact hh
  have hψdiff := contDiff_scalarTailCutoff.differentiable (by simp)
  have hgrad := gradientFun_comp g (hψdiff (q x))
    (q.contMDiff.mdifferentiableAt (by simp))
  constructor
  · have heq : Real.sqrt (normGradSqFun g (scalarTailCutoffMap S V hV) x) =
        |deriv scalarTailCutoff (q x)| * Real.sqrt (normGradSqFun g q x) := by
      change Real.sqrt (g.inner x (gradientFun g (fun y => scalarTailCutoff (q y)) x)
        (gradientFun g (fun y => scalarTailCutoff (q y)) x)) = _
      rw [hgrad, Riemannian.sqrt_inner_smul]
      rfl
    rw [heq]
    calc
      _ ≤ C * (D * Real.sqrt (S x)) :=
        mul_le_mul (hder (q x)).1 hqgrad (Real.sqrt_nonneg _) hC
      _ ≤ K * Real.sqrt (S x) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKD (Real.sqrt_nonneg _)
  · have heq := weightedLaplacian_smooth_scalar_comp g f q contDiff_scalarTailCutoff x
    change weightedLaplacian g f (scalarTailCutoffMap S V hV) x = _ at heq
    rw [heq]
    calc
      _ ≤ |deriv scalarTailCutoff (q x) * weightedLaplacian g f q x| +
          |deriv (deriv scalarTailCutoff) (q x) * normGradSqFun g q x| := abs_add_le _ _
      _ ≤ C * (B' * S x) + C * (D ^ 2 * S x) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq0]
        exact add_le_add
          (mul_le_mul (hder (q x)).1 hqlap (abs_nonneg _) hC)
          (mul_le_mul (hder (q x)).2 hqgradSq hq0 hC)
      _ ≤ K * S x := by
        have hh := mul_le_mul_of_nonneg_right hKB hS0
        nlinarith

end RicciFlow.VolumeDichotomy

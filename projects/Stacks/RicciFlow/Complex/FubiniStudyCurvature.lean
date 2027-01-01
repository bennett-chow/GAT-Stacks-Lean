/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.FubiniStudyPotential
import Mathlib.Analysis.Calculus.FDeriv.Star

/-! # The curvature of the Fubini–Study metric

Source: Differential Geometry Stacks Project, *complex geometry*,
`kahler-geometry/kahler-curvature.html#projective-space` (with `#fubini-study-second-derivatives`,
`#bisectional-angle` and `#product`).

**Setting.** In the affine chart `ℂⁿ` of `ℂℙⁿ` write `D(y) = 1 + |y|² = 1 + ∑ₘ |yₘ|²`. The
Fubini–Study metric has components
`g_{k l̄}(y) = (D(y) δₖₗ − ȳₖ yₗ) / D(y)²`,
the complex Hessian of the potential `log D` (`complexHessian_log_one_add_normSq` in
`RicciFlow.Complex.FubiniStudyPotential`). At the origin `g_{k l̄}(0) = δₖₗ`. The curvature of a
Kähler metric is `R_{i j̄ k l̄} = −∂ᵢ∂̄ⱼ g_{k l̄} + g^{p q̄} ∂ᵢ g_{k q̄} ∂̄ⱼ g_{p l̄}`; the
first derivatives of `g` vanish at the origin, so there `R_{i j̄ k l̄}(0) = −∂ᵢ∂̄ⱼ g_{k l̄}(0)`.
The minus sign is the convention that makes the round metric positively curved: without it one
would get holomorphic sectional curvature `−2`.

**Results.**

* `complexHessian_fubiniStudy_origin`: `∂ᵢ∂̄ⱼ g_{k l̄}(0) = −(δᵢⱼ δₖₗ + δᵢₗ δₖⱼ)`, so
  `R_{i j̄ k l̄}(0) = δᵢⱼ δₖₗ + δᵢₗ δₖⱼ` (`curvatureTensor`, and
  `neg_complexHessian_eq_curvatureTensor`). Here `∂ᵢ∂̄ⱼ` is the Wirtinger complex Hessian
  `complexHessian` of `RicciFlow.Complex.Wirtinger` (factor `½` in each of `∂` and `∂̄`).
* `curvature_contract`: for `Z, W ∈ ℂⁿ`,
  `R(Z, Z̄, W, W̄) = ∑ R_{i j̄ k l̄} Zᵢ Z̄ⱼ W_k W̄ₗ = |Z|² |W|² + |⟨W, Z⟩|²`,
  with `⟨W, Z⟩ = ∑ W̄ᵢ Zᵢ`.
* `bisectionalCurvature_eq`, `bisectionalCurvature_mem_Icc`: for `Z, W ≠ 0` the bisectional
  curvature `B(Z, W) = R(Z, Z̄, W, W̄) / (|Z|² |W|²)` equals `1 + |⟨W, Z⟩|² / (|Z|² |W|²)`
  and lies in `[1, 2]` (the upper bound is Cauchy–Schwarz).
* `holomorphicSectional_eq_two`: the holomorphic sectional curvature `B(Z, Z)` is `2`.
* `bisectionalCurvature_of_orthogonal`: `B(Z, W) = 1` for orthogonal complex lines.
* `ricci_trace`: `∑ₖ R_{i j̄ k k̄} = (n + 1) δᵢⱼ`, i.e. `Ric = (n + 1) g` at the origin.

**The computation (page `#fubini-study-second-derivatives`).** Write `u = D⁻¹`, so
`g_{k l̄} = δₖₗ u − ȳₖ yₗ u²`. Since `∂̄ⱼ D = yⱼ`, `∂̄ⱼ u = −u² yⱼ`; also `∂̄ⱼ ȳₖ = δⱼₖ` and
`∂̄ⱼ yₗ = 0`. Hence (`partialZbar_metric`)
`∂̄ⱼ g_{k l̄} = −δₖₗ u² yⱼ − δⱼₖ yₗ u² + 2 ȳₖ yₗ yⱼ u³`.
At the origin `u = 1` and `∂ᵢ u = −u² ȳᵢ = 0`, while `∂ᵢ yⱼ = δᵢⱼ` and `∂ᵢ ȳₖ = 0`; the cubic
term has zero derivative. So `∂ᵢ∂̄ⱼ g_{k l̄}(0) = −δₖₗ δᵢⱼ − δⱼₖ δᵢₗ`.

Because `ℂℙⁿ` is homogeneous under `U(n + 1)`, which acts by holomorphic isometries and moves
any point to the origin of a chart, the values at the origin determine the curvature
everywhere; this file proves the computation at the origin only.
-/

namespace RicciFlow.Complex.FubiniStudyCurvature

open RicciFlow.Complex.Wirtinger RicciFlow.Complex.FubiniStudyPotential

/-- The curvature tensor of the Fubini–Study metric at the origin of an affine chart,
`R_{i j̄ k l̄} = δᵢⱼ δₖₗ + δᵢₗ δₖⱼ`. The sign convention is `R_{i j̄ k l̄} = −∂ᵢ∂̄ⱼ g_{k l̄}` at a
point where `d g = 0` (see `neg_complexHessian_eq_curvatureTensor`), so that the holomorphic
sectional curvature is `+2`. -/
def curvatureTensor {n : ℕ} (i j k l : Fin n) : ℂ :=
  (if i = j ∧ k = l then 1 else 0) + (if i = l ∧ k = j then 1 else 0)

/-- The bisectional curvature of the Fubini–Study metric at the origin,
`B(Z, W) = R(Z, Z̄, W, W̄) / (|Z|² |W|²)` with `R(Z, Z̄, W, W̄) = ∑ R_{i j̄ k l̄} Zᵢ Z̄ⱼ W_k W̄ₗ`
and `|Z|² = ∑ |Zᵢ|²` (the metric at the origin is `δₖₗ`). The numerator is real by
`curvature_contract`; we take its real part. For `Z = W` this is the holomorphic sectional
curvature. If `Z = 0` or `W = 0`, Lean's division by zero gives `0`. -/
noncomputable def bisectionalCurvature {n : ℕ} (Z W : Fin n → ℂ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, curvatureTensor i j k l * Z i * star (Z j) * W k * star (W l)).re /
    ((∑ i, Complex.normSq (Z i)) * ∑ i, Complex.normSq (W i))

/-- The inverse weight `u(y) = D(y)⁻¹ = (1 + |y|²)⁻¹`, as a complex number. Its real derivative
is `hasFDerivAt_inv_one_add`; `u(0) = 1`. -/
noncomputable def invWeight {n : ℕ} (y : Fin n → ℂ) : ℂ :=
  (((1 + ∑ m, Complex.normSq (y m))⁻¹ : ℝ) : ℂ)

/-- `u(0) = 1`, since `D(0) = 1`. -/
theorem invWeight_zero {n : ℕ} : invWeight (0 : Fin n → ℂ) = 1 := by
  simp [invWeight]

/-- The Fubini–Study components rewritten with `u = D⁻¹`:
`(D δₖₗ − ȳₖ yₗ) / D² = δₖₗ u − ȳₖ yₗ u²`. Uses `D > 0` to clear denominators. -/
theorem metric_eq {n : ℕ} (k l : Fin n) :
    (fun y : Fin n → ℂ =>
        (((1 + ∑ m, Complex.normSq (y m) : ℝ) : ℂ) * (if k = l then 1 else 0) -
          star (y k) * y l) / ((1 + ∑ m, Complex.normSq (y m) : ℝ) : ℂ) ^ 2) =
      fun y => (if k = l then 1 else 0) * invWeight y -
        star (y k) * y l * (invWeight y * invWeight y) := by
  funext y
  have hw : ((1 + ∑ m, Complex.normSq (y m) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (one_add_sum_normSq_pos y).ne'
  rw [invWeight, Complex.ofReal_inv]
  field_simp

/-- **First derivative.** `∂̄ⱼ g_{k l̄} = −δₖₗ u² yⱼ − δⱼₖ yₗ u² + 2 ȳₖ yₗ yⱼ u³` at every
point, from the product rule with `∂̄ⱼ u = −u² yⱼ`, `∂̄ⱼ ȳₖ = δⱼₖ` and `∂̄ⱼ yₗ = 0`. -/
theorem partialZbar_metric {n : ℕ} (j k l : Fin n) :
    partialZbar (fun y : Fin n → ℂ => (if k = l then 1 else 0) * invWeight y -
        star (y k) * y l * (invWeight y * invWeight y)) (Pi.single j 1) =
      fun y => -(if k = l then 1 else 0) * (invWeight y * invWeight y) * y j -
        (if j = k then 1 else 0) * y l * (invWeight y * invWeight y) +
        2 * star (y k) * y l * y j * (invWeight y * invWeight y * invWeight y) := by
  funext y
  have hu : HasFDerivAt invWeight _ y := hasFDerivAt_inv_one_add y
  have hc (m : Fin n) : HasFDerivAt (fun y : Fin n → ℂ => y m)
      (ContinuousLinearMap.proj (R := ℝ) m) y := hasFDerivAt_apply m y
  have hk := (hc k).star
  have hl := hc l
  have hg : HasFDerivAt (fun y : Fin n → ℂ => (if k = l then 1 else 0) * invWeight y -
      star (y k) * y l * (invWeight y * invWeight y)) _ y :=
    (hu.const_mul (if k = l then (1 : ℂ) else 0)).sub ((hk.mul hl).mul (hu.mul hu))
  rw [partialZbar, hg.fderiv, smul_single_one]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sum_normSq_deriv_single, ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  have hw0 : (1 + ∑ i, Complex.normSq (y i)) ≠ 0 := (one_add_sum_normSq_pos y).ne'
  simp only [invWeight]
  generalize (1 + ∑ i, Complex.normSq (y i)) = w at hw0 ⊢
  simp only [Pi.single_apply]
  split_ifs <;> subst_vars <;> (try exact absurd rfl ‹¬_ = _›) <;>
    apply Complex.ext <;> simp [sq] <;> field_simp <;> ring

/-- **Second derivative of the Fubini–Study metric at the origin.**
`∂ᵢ∂̄ⱼ g_{k l̄}(0) = −(δᵢⱼ δₖₗ + δᵢₗ δₖⱼ)`, where
`g_{k l̄}(y) = (D(y) δₖₗ − ȳₖ yₗ) / D(y)²`, `D(y) = 1 + |y|²`, and `∂ᵢ∂̄ⱼ` is the Wirtinger
complex Hessian in the coordinate directions `eᵢ`, `eⱼ`. The proof differentiates the formula of
`partialZbar_metric` at `0`, where `u = 1`, `∂ᵢ u = 0` and the cubic term has zero
derivative. No hypothesis is needed. -/
theorem complexHessian_fubiniStudy_origin {n : ℕ} (i j k l : Fin n) :
    complexHessian (fun y : Fin n → ℂ =>
        (((1 + ∑ m, Complex.normSq (y m) : ℝ) : ℂ) * (if k = l then 1 else 0) -
          star (y k) * y l) / ((1 + ∑ m, Complex.normSq (y m) : ℝ) : ℂ) ^ 2)
      0 (Pi.single i 1) (Pi.single j 1) =
    -((if i = j ∧ k = l then 1 else 0) + (if i = l ∧ k = j then 1 else 0)) := by
  rw [metric_eq, complexHessian, partialZbar_metric]
  have hu : HasFDerivAt invWeight _ (0 : Fin n → ℂ) := hasFDerivAt_inv_one_add 0
  have hc (m : Fin n) : HasFDerivAt (fun y : Fin n → ℂ => y m)
      (ContinuousLinearMap.proj (R := ℝ) m) 0 := hasFDerivAt_apply m 0
  have hk := (hc k).star
  have huu := hu.mul hu
  have hA : HasFDerivAt (fun y : Fin n → ℂ =>
      -(if k = l then 1 else 0) * (invWeight y * invWeight y) * y j -
        (if j = k then 1 else 0) * y l * (invWeight y * invWeight y) +
        2 * star (y k) * y l * y j * (invWeight y * invWeight y * invWeight y)) _ 0 :=
    (((huu.const_mul (-(if k = l then 1 else 0))).mul (hc j)).sub
      (((hc l).const_mul (if j = k then 1 else 0)).mul huu)).add
      ((((hk.const_mul 2).mul (hc l)).mul (hc j)).mul (huu.mul hu))
  rw [partialZ, hA.fderiv, smul_single_one]
  simp only [invWeight_zero, one_div, Pi.mul_apply, neg_mul, ite_mul, one_mul, zero_mul,
    Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero, one_pow, inv_one,
    ContinuousLinearMap.zero_comp, smul_zero, ContinuousLinearMap.comp_zero, smul_add,
    ite_smul, one_smul, smul_ite, mul_zero, RCLike.star_def, star_zero, add_apply,
    sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    zero_add, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, starL'_apply,
    neg_add_rev]
  clear hA huu hk hc hu
  simp only [eq_comm (a := k) (b := j)]
  by_cases hjk : j = k <;> by_cases hkl : k = l <;> by_cases hij : i = j <;>
    by_cases hil : i = l <;> subst_vars <;> simp_all [Complex.ext_iff] <;> norm_num

/-- The curvature at the origin, `R_{i j̄ k l̄}(0) = −∂ᵢ∂̄ⱼ g_{k l̄}(0)`, is `curvatureTensor`. -/
theorem neg_complexHessian_eq_curvatureTensor {n : ℕ} (i j k l : Fin n) :
    -complexHessian (fun y : Fin n → ℂ =>
        (((1 + ∑ m, Complex.normSq (y m) : ℝ) : ℂ) * (if k = l then 1 else 0) -
          star (y k) * y l) / ((1 + ∑ m, Complex.normSq (y m) : ℝ) : ℂ) ^ 2)
      0 (Pi.single i 1) (Pi.single j 1) = curvatureTensor i j k l := by
  rw [complexHessian_fubiniStudy_origin, neg_neg, curvatureTensor]

/-- **The curvature form.** For `Z, W ∈ ℂⁿ`,
`∑ R_{i j̄ k l̄} Zᵢ Z̄ⱼ W_k W̄ₗ = |Z|² |W|² + |⟨W, Z⟩|²` with `⟨W, Z⟩ = ∑ W̄ᵢ Zᵢ`. The term
`δᵢⱼ δₖₗ` gives `|Z|² |W|²`; the term `δᵢₗ δₖⱼ` gives `⟨W, Z⟩ · conj ⟨W, Z⟩`. -/
theorem curvature_contract {n : ℕ} (Z W : Fin n → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, curvatureTensor i j k l * Z i * star (Z j) * W k * star (W l) =
      (((∑ i, Complex.normSq (Z i)) * (∑ i, Complex.normSq (W i)) +
        Complex.normSq (∑ i, star (W i) * Z i) : ℝ) : ℂ) := by
  simp only [curvatureTensor, add_mul, Finset.sum_add_distrib, ite_and]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.ofReal_sum,
    Complex.ofReal_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.star_def, map_mul, Complex.conj_conj]
    ring

/-- `|Z|² = ∑ |Zᵢ|² > 0` for `Z ≠ 0`. -/
theorem sum_normSq_pos {n : ℕ} {Z : Fin n → ℂ} (hZ : Z ≠ 0) : 0 < ∑ i, Complex.normSq (Z i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hZ
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩

/-- Cauchy–Schwarz on `ℂⁿ`: `|⟨W, Z⟩|² ≤ |Z|² |W|²`, from the triangle inequality and the
real Cauchy–Schwarz inequality for `(|Zᵢ|)` and `(|Wᵢ|)`. -/
theorem normSq_sum_le {n : ℕ} (Z W : Fin n → ℂ) :
    Complex.normSq (∑ i, star (W i) * Z i) ≤
      (∑ i, Complex.normSq (Z i)) * ∑ i, Complex.normSq (W i) := by
  have h1 : ‖∑ i, star (W i) * Z i‖ ≤ ∑ i, ‖Z i‖ * ‖W i‖ :=
    (norm_sum_le _ _).trans_eq (by simp [mul_comm])
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖Z i‖) (fun i => ‖W i‖)
  simp only [Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- **Bisectional curvature.** For `Z, W ≠ 0`,
`B(Z, W) = 1 + |⟨W, Z⟩|² / (|Z|² |W|²)`, i.e. `1 + cos² θ` where `θ` is the Hermitian angle
between the complex lines. The hypotheses make `|Z|² |W|² > 0`. -/
theorem bisectionalCurvature_eq {n : ℕ} {Z W : Fin n → ℂ} (hZ : Z ≠ 0) (hW : W ≠ 0) :
    bisectionalCurvature Z W = 1 + Complex.normSq (∑ i, star (W i) * Z i) /
      ((∑ i, Complex.normSq (Z i)) * ∑ i, Complex.normSq (W i)) := by
  have hp := mul_pos (sum_normSq_pos hZ) (sum_normSq_pos hW)
  rw [bisectionalCurvature, curvature_contract, Complex.ofReal_re, add_div, div_self hp.ne']

/-- **Pinching.** For `Z, W ≠ 0`, `1 ≤ B(Z, W) ≤ 2`. The lower bound holds since
`|⟨W, Z⟩|² ≥ 0`; the upper bound is Cauchy–Schwarz (`normSq_sum_le`). -/
theorem bisectionalCurvature_mem_Icc {n : ℕ} {Z W : Fin n → ℂ} (hZ : Z ≠ 0) (hW : W ≠ 0) :
    bisectionalCurvature Z W ∈ Set.Icc (1 : ℝ) 2 := by
  have hp := mul_pos (sum_normSq_pos hZ) (sum_normSq_pos hW)
  rw [bisectionalCurvature_eq hZ hW]
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (Complex.normSq_nonneg _) hp.le)
  · have := (div_le_one hp).2 (normSq_sum_le Z W)
    linarith

/-- **Holomorphic sectional curvature.** For `Z ≠ 0`, `B(Z, Z) = 2`, since `⟨Z, Z⟩ = |Z|²`.
This is the normalization of `ℂℙⁿ` with constant holomorphic sectional curvature `2`; for
`n = 1` it is the Gaussian curvature `2` of the sphere of area `2π`. -/
theorem holomorphicSectional_eq_two {n : ℕ} {Z : Fin n → ℂ} (hZ : Z ≠ 0) :
    bisectionalCurvature Z Z = 2 := by
  have hp := sum_normSq_pos hZ
  have hs : ∑ i, star (Z i) * Z i = ((∑ i, Complex.normSq (Z i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_conj_mul_self).symm
  rw [bisectionalCurvature_eq hZ hZ, hs, Complex.normSq_ofReal, div_self (mul_pos hp hp).ne']
  norm_num

/-- **Orthogonal lines.** If `Z, W ≠ 0` and `⟨W, Z⟩ = 0`, then `B(Z, W) = 1`. -/
theorem bisectionalCurvature_of_orthogonal {n : ℕ} {Z W : Fin n → ℂ} (hZ : Z ≠ 0)
    (hW : W ≠ 0) (hZW : ∑ i, star (W i) * Z i = 0) :
    bisectionalCurvature Z W = 1 := by
  rw [bisectionalCurvature_eq hZ hW, hZW, map_zero, zero_div, add_zero]

/-- **Ricci curvature.** `R_{i j̄} = ∑ₖ R_{i j̄ k k̄} = (n + 1) δᵢⱼ`: the trace over `k = l`
(the inverse metric is `δ` at the origin) gives `n δᵢⱼ` from `δᵢⱼ δₖₖ` and `δᵢⱼ` from
`δᵢₖ δₖⱼ`. Thus `Ric = (n + 1) g`: the Fubini–Study metric is Kähler–Einstein. -/
theorem ricci_trace {n : ℕ} (i j : Fin n) :
    ∑ k, curvatureTensor i j k k = ((n : ℂ) + 1) * (if i = j then 1 else 0) := by
  simp only [curvatureTensor, Finset.sum_add_distrib, and_true]
  by_cases h : i = j
  · subst h
    have hx : ∀ x, (i = x ∧ x = i) ↔ i = x := fun x => ⟨And.left, fun h => ⟨h, h.symm⟩⟩
    simp only [hx, ite_true, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [h, ite_false, Finset.sum_const_zero, zero_add, mul_zero]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right_iff.2 fun hx => absurd (hx.1.trans hx.2) h

end RicciFlow.Complex.FubiniStudyCurvature

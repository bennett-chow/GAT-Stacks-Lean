/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Module

/-! # Clifford multiplication by four connection directions

Source: DG Stacks, *Adjoint and unique continuation*,
`/threetheorems/gauge-theory/unique-continuation/adjoint.html`
(sections `#four-tests`, `#tests`, `#correction`, `#coulomb`, `#product`).

At one point `x` of a spin^c four-manifold we use the quaternion model
`S⁺ ≅ S⁻ ≅ T*ₓX ≅ ℍ = ℝ⁴`. The real inner product is Mathlib's Euclidean product on `ℍ`,
`⟪x, y⟫ = Re (x * star y)`, the same as the coordinate dot product, with `‖x‖² = normSq x`.
A covector `ξ` acts by Clifford multiplication `ψ ↦ ξ * ψ` from `S⁺` to `S⁻`; its adjoint is
`χ ↦ star ξ * χ`. The complex structure on spinors is right multiplication by `i`, which
commutes with this left action.

Results proved here.
* Clifford relations: the adjoint formula, `star ξ * (ξ * ψ) = |ξ|² ψ`, and on
  `S = S⁺ ⊕ S⁻` the operator `C̃(ξ)(ψ, χ) = (-(star ξ) χ, ξ ψ)` satisfies `C̃(ξ)² = -|ξ|²`, is
  skew-adjoint, and `J ∘ C̃(ξ)` (an imaginary covector `iξ`) is self-adjoint with
  `‖J (ξ ψ)‖ = ‖ξ‖ ‖ψ‖`.
* Four tests: for `ψ ≠ 0` the real-linear map `ξ ↦ ξ ψ` is bijective; the four images
  `e_a ψ` of the standard basis `1, i, j, k` are orthogonal with squared length `|ψ|²`;
  hence a spinor `χ` with `⟪e_a ψ, χ⟫ = 0` for all four `a` vanishes.
* The variation identity for `(D + (t/2) C(b)) (ψ + t φ)` and the Coulomb correction
  `T(b - dh, φ + hψ/2) = T(b, φ)` in an abstract linear setting.
* The kernel bound `c ^ j / (a ^ 4 * b ^ j) ≤ 2 ^ j (a⁻⁴ + b⁻⁴)` for `1 ≤ a, b`,
  `1 ≤ c ≤ a + b`, `j ≤ 4`, and the triangle inequality for `⟨x⟩ = √(1 + ‖x‖²)`.

The analytic statements of the page (unique continuation, the submersion property, the
`H⁴` multiplication estimate) are not proved here; these are their pointwise algebraic cores.
-/

namespace RicciFlow.Gauge.CliffordFourTests

open Quaternion

/-- The quaternion `i = ⟨0, 1, 0, 0⟩`. Right multiplication by it is the complex structure
on spinors. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The standard real basis `e₀, e₁, e₂, e₃ = 1, i, j, k` of `ℍ = T*ₓX`. -/
def basis4 : Fin 4 → ℍ[ℝ] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- The complex structure `J x = x * i` on a spinor space `S^± ≅ ℍ` (right multiplication). -/
def cxJ (x : ℍ[ℝ]) : ℍ[ℝ] := x * qi

/-- Clifford multiplication by a covector `ξ` on `S = S⁺ ⊕ S⁻ ≅ ℍ × ℍ`, in block form
`C̃(ξ) = [[0, -star ξ], [ξ, 0]]`: `(ψ, χ) ↦ (-(star ξ * χ), ξ * ψ)`. -/
def cliff (ξ : ℍ[ℝ]) (u : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] := (-(star ξ * u.2), ξ * u.1)

/-- The complex structure on `S⁺ ⊕ S⁻`, acting by `cxJ` on both components. -/
def cxJPair (u : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] := (cxJ u.1, cxJ u.2)

/-- The real inner product on `S⁺ ⊕ S⁻`: the sum of the two component inner products. -/
def pinner (u v : ℍ[ℝ] × ℍ[ℝ]) : ℝ := inner ℝ u.1 v.1 + inner ℝ u.2 v.2

/-- The first-order part of the Seiberg–Witten Dirac map at `(A, ψ)` in the direction
`(b, φ)`: `T(b, φ) = D φ + ½ C(b) ψ`. -/
noncomputable def linT {B E F : Type*} [AddCommGroup B] [Module ℝ B] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (D : E →ₗ[ℝ] F) (C : B →ₗ[ℝ] E →ₗ[ℝ] F) (ψ : E) (b : B)
    (φ : E) : F :=
  D φ + (1 / 2 : ℝ) • C b ψ

/-- Mathlib's real inner product on `ℍ` is the coordinate dot product. -/
theorem inner_eq_coord (x y : ℍ[ℝ]) :
    inner ℝ x y = x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK := by
  rw [Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- Right multiplication by `ψ` scales inner products by `|ψ|²`:
`⟪x ψ, y ψ⟫ = |ψ|² ⟪x, y⟫`. -/
theorem inner_mul_mul_right (x y ψ : ℍ[ℝ]) :
    inner ℝ (x * ψ) (y * ψ) = Quaternion.normSq ψ * inner ℝ x y := by
  rw [inner_eq_coord, inner_eq_coord, Quaternion.normSq_def']
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- The unit quaternion `i` has norm one. -/
theorem norm_qi : ‖qi‖ = 1 := by
  have h : ‖qi‖ * ‖qi‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [qi]
  nlinarith [norm_nonneg qi]

/-- Adjoint of Clifford multiplication: `⟪ξ ψ, χ⟫ = ⟪ψ, star ξ χ⟫`. -/
theorem inner_mul_left_adjoint (ξ ψ χ : ℍ[ℝ]) :
    inner ℝ (ξ * ψ) χ = inner ℝ ψ (star ξ * χ) := by
  rw [inner_eq_coord, inner_eq_coord]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- The Clifford relation `star ξ * (ξ * ψ) = |ξ|² ψ`. -/
theorem star_mul_mul (ξ ψ : ℍ[ℝ]) : star ξ * (ξ * ψ) = normSq ξ • ψ := by
  rw [← mul_assoc, Quaternion.star_mul_self, Quaternion.coe_mul_eq_smul]

/-- `C̃(ξ)² = -|ξ|²` on `S⁺ ⊕ S⁻`. -/
theorem cliff_cliff (ξ : ℍ[ℝ]) (u : ℍ[ℝ] × ℍ[ℝ]) :
    cliff ξ (cliff ξ u) = -(normSq ξ • u) := by
  simp only [cliff, mul_neg, ← mul_assoc, Quaternion.star_mul_self, Quaternion.self_mul_star,
    Quaternion.coe_mul_eq_smul]
  rfl

/-- `C̃(ξ)` is skew-adjoint. -/
theorem pinner_cliff (ξ : ℍ[ℝ]) (u v : ℍ[ℝ] × ℍ[ℝ]) :
    pinner (cliff ξ u) v = -pinner u (cliff ξ v) := by
  simp only [pinner, cliff, inner_eq_coord, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg,
    Quaternion.imJ_neg, Quaternion.imK_neg]
  ring

/-- `J ∘ C̃(ξ)` is self-adjoint. -/
theorem pinner_cxJPair_cliff (ξ : ℍ[ℝ]) (u v : ℍ[ℝ] × ℍ[ℝ]) :
    pinner (cxJPair (cliff ξ u)) v = pinner u (cxJPair (cliff ξ v)) := by
  simp only [pinner, cliff, cxJPair, cxJ, qi, inner_eq_coord, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_neg,
    Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]
  ring

/-- `‖J (ξ ψ)‖ = ‖ξ‖ ‖ψ‖`. -/
theorem norm_cxJ_mul (ξ ψ : ℍ[ℝ]) : ‖cxJ (ξ * ψ)‖ = ‖ξ‖ * ‖ψ‖ := by
  rw [cxJ, norm_mul, norm_mul, norm_qi, mul_one]

/-- For `ψ ≠ 0`, `ξ ↦ ξ ψ` is a real-linear bijection. -/
theorem mulRight_bijective {ψ : ℍ[ℝ]} (hψ : ψ ≠ 0) :
    Function.Bijective (LinearMap.mulRight ℝ ψ) := by
  refine ⟨fun x y hxy => mul_right_cancel₀ hψ ?_, fun χ => ⟨χ * ψ⁻¹, ?_⟩⟩
  · simpa only [LinearMap.mulRight_apply] using hxy
  · rw [LinearMap.mulRight_apply, inv_mul_cancel_right₀ hψ]

/-- Orthogonality of the four tests. -/
theorem inner_basis4_mul (ψ : ℍ[ℝ]) (a b : Fin 4) :
    inner ℝ (basis4 a * ψ) (basis4 b * ψ) = if a = b then normSq ψ else 0 := by
  rw [inner_mul_mul_right, inner_eq_coord]
  fin_cases a <;> fin_cases b <;> simp [basis4]

/-- Four tests force vanishing. -/
theorem eq_zero_of_four_tests {ψ χ : ℍ[ℝ]} (hψ : ψ ≠ 0)
    (htest : ∀ a : Fin 4, inner ℝ (basis4 a * ψ) χ = 0) : χ = 0 := by
  have hn : Quaternion.normSq ψ ≠ 0 := Quaternion.normSq_ne_zero.mpr hψ
  set ξ := χ * ψ⁻¹ with hξ
  have hχ : χ = ξ * ψ := by rw [hξ, inv_mul_cancel_right₀ hψ]
  have h0 : ∀ a : Fin 4, inner ℝ (basis4 a) ξ = 0 := fun a => by
    have := htest a
    rw [hχ, inner_mul_mul_right] at this
    exact (mul_eq_zero.mp this).resolve_left hn
  have hξ0 : ξ = 0 := by
    have e0 := h0 0
    have e1 := h0 1
    have e2 := h0 2
    have e3 := h0 3
    simp [basis4, inner_eq_coord] at e0 e1 e2 e3
    ext <;> simp [e0, e1, e2, e3]
  rw [hχ, hξ0, zero_mul]

/-- Variation identity. -/
theorem variation {B E F : Type*} [AddCommGroup B] [Module ℝ B] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (D : E →ₗ[ℝ] F) (C : B →ₗ[ℝ] E →ₗ[ℝ] F) (b : B)
    (ψ φ : E) (t : ℝ) :
    (D + (t / 2) • C b) (ψ + t • φ) = D ψ + t • linT D C ψ b φ + (t ^ 2 / 2) • C b φ := by
  simp only [linT, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  module

/-- Coulomb correction. -/
theorem linT_coulomb {B E F : Type*} [AddCommGroup B] [Module ℝ B] [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] (D : E →ₗ[ℝ] F) (C : B →ₗ[ℝ] E →ₗ[ℝ] F)
    (M : F →ₗ[ℝ] F) (b g : B) (ψ φ η : E) (hLeib : D η = C g ψ + M (D ψ))
    (hψ : D ψ = 0) :
    linT D C ψ (b - g) (φ + (1 / 2 : ℝ) • η) = linT D C ψ b φ := by
  simp only [linT, map_add, map_smul, map_sub, LinearMap.sub_apply, hLeib, hψ, map_zero,
    add_zero]
  module

/-- Kernel bound. -/
theorem kernel_bound {a b c : ℝ} {j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hcab : c ≤ a + b) (hj : j ≤ 4) :
    c ^ j / (a ^ 4 * b ^ j) ≤ 2 ^ j * (a⁻¹ ^ 4 + b⁻¹ ^ 4) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨m, hm⟩ : ∃ m, 4 = j + m := ⟨4 - j, by omega⟩
  have h2j : (0 : ℝ) ≤ 2 ^ j := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hsplit : 2 ^ j * (a⁻¹ ^ 4 + b⁻¹ ^ 4) * (a ^ 4 * b ^ j) =
      2 ^ j * (a⁻¹ ^ 4 * (a ^ 4 * b ^ j)) + 2 ^ j * (b⁻¹ ^ 4 * (a ^ 4 * b ^ j)) := by ring
  have hA : a⁻¹ ^ 4 * (a ^ 4 * b ^ j) = b ^ j := by field_simp
  have hB0 : 0 ≤ b⁻¹ ^ 4 * (a ^ 4 * b ^ j) := by positivity
  rw [hsplit, hA]
  rcases le_total b a with hab | hab
  · -- `a ≥ b`: then `c ≤ 2a`, and `a ^ (j - 4) ≤ b ^ (j - 4)` because `j ≤ 4`.
    have hkey : a ^ j * b ^ 4 ≤ a ^ 4 * b ^ j := by
      rw [hm, pow_add, pow_add]
      calc a ^ j * (b ^ j * b ^ m) = (a ^ j * b ^ j) * b ^ m := by ring
        _ ≤ (a ^ j * b ^ j) * a ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le hab m) (by positivity)
        _ = a ^ j * a ^ m * b ^ j := by ring
    have hB : a ^ j ≤ b⁻¹ ^ 4 * (a ^ 4 * b ^ j) := by
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hkey
    have hc2 : c ^ j ≤ 2 ^ j * a ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hc0 (by linarith) j
    have : 0 ≤ 2 ^ j * b ^ j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hB h2j]
  · -- `a ≤ b`: then `c ≤ 2b`, and the first term already suffices.
    have hc2 : c ^ j ≤ 2 ^ j * b ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hc0 (by linarith) j
    nlinarith [mul_nonneg h2j hB0]

/-- Triangle inequality for the Japanese bracket. -/
theorem japanese_triangle {E : Type*} [SeminormedAddCommGroup E] (n k : E) :
    √(1 + ‖n‖ ^ 2) ≤ √(1 + ‖k‖ ^ 2) + √(1 + ‖n - k‖ ^ 2) := by
  have hx := norm_nonneg k
  have hy := norm_nonneg (n - k)
  have hn := norm_nonneg n
  have htri : ‖n‖ ≤ ‖k‖ + ‖n - k‖ := by
    simpa using norm_add_le k (n - k)
  have hA : ‖k‖ ≤ √(1 + ‖k‖ ^ 2) := by
    calc ‖k‖ = √(‖k‖ ^ 2) := (Real.sqrt_sq hx).symm
      _ ≤ √(1 + ‖k‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hB : ‖n - k‖ ≤ √(1 + ‖n - k‖ ^ 2) := by
    calc ‖n - k‖ = √(‖n - k‖ ^ 2) := (Real.sqrt_sq hy).symm
      _ ≤ √(1 + ‖n - k‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hA2 : √(1 + ‖k‖ ^ 2) ^ 2 = 1 + ‖k‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : √(1 + ‖n - k‖ ^ 2) ^ 2 = 1 + ‖n - k‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsum : 0 ≤ √(1 + ‖k‖ ^ 2) + √(1 + ‖n - k‖ ^ 2) := by positivity
  rw [← Real.sqrt_sq hsum]
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul hA hB hy (hx.trans hA), mul_le_mul htri htri hn (by positivity)]

end RicciFlow.Gauge.CliffordFourTests

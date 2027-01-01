/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The equation for relative momentum on a surface: the pointwise algebra

Source: DG Stacks, *Ricci flow on surfaces · The equation for relative momentum*
(`riemannian-geometry/ricci-flow/surfaces/momentum.html`).

On the sphere of area `8π` with `g_t = (1 - R) g`, `Δf = 1 - R`, the page studies the
diffusing density `ρ = aR + b` (`b = e⁻ᵗ`, `a = 1 - b`, `k = b/a`), the area velocity
`X = -∇f`, the density velocity `V = -∇ log ρ`, the relative velocity `U = V - X` and the
momentum one-form `π = -dρ + ρ df`. At one point, in an orthonormal frame (so the metric is the
identity), the derivatives become vectors and matrices. We check the algebraic steps:

* `momentum_balance`: the four terms of `∂ₜπ - Rπ`, given `ρₜ = Δρ + (R-1)ρ` and
  `fₜ = 1 - R + f`, combine to `-dΔρ + (Δρ) df + dρ - 2ρ dR`;
* `mass_defect`: for `ρ = (1 - b)R + b`, `2(R dρ - ρ dR) = -2b dR`;
* `traceFree_symProd`: in dimension two, `2 (dρ ⊙ df)° = dρ ⊗ df + df ⊗ dρ - ⟨dρ, df⟩ g`;
* `flux_shift`, `shear_divergence`: if `dR = -(R + k) V` with `k = b/a`, `ρ = aR + b`, `a ≠ 0`,
  then `-b dR = ρ k V`; and with `X = -df`, `R df - dR = R U + k V` (the identity
  `2 div M = R df - dR` is not checked);
* `stress_form`: `2(∇²ρ - dρ ⊙ df)° = 2ρ (B + N)°` with `B = ∇² log ρ + (R/2) g` and
  `N = V ⊙ U`;
* `observer_shift_derivative`: for `U_s = V_s - X`, `V_s = -∇ log (R + s)`, entrywise
  `∂ₛ (U_s ⊗ U_s) = -2 (V_s ⊙ U_s)/(R + s)`;
* `test_reaction`: at the page's test values (`U = V = 0`, `A = 0`, `B = -kI/2`) and with
  `k' = -k(1 + k)`, the reaction of `C + kI/2` is `-(1 + 2k)(R + k)/2`, negative when `R + k > 0`
  and `k ≥ 0`.

Not proved here: the tensor evolution equations themselves (the contracted Hessian identity,
Bochner's formula, the commutators in a moving frame), the momentum balance
`∂ₜ(e⁻ᵗπ dμ) = -e⁻ᵗ (div T) dμ`, the identity `T = -C(P) + 2ρM + 2bRg`, the velocity law
`DU = (R/2)U + (kI + 2A)V`, the identity for `D|U|²`, and the equation for `DC`.
-/

namespace RicciFlow.Geometry.RicciFlowExamples.RelativeMomentum

open Matrix

/-- The averaged tensor product `x ⊙ y = (x ⊗ y + y ⊗ x)/2`. -/
noncomputable def symProd {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (vecMulVec x y + vecMulVec y x)

/-- The trace-free part `M° = M - (tr M / n) I` of a square matrix of size `n`. -/
noncomputable def traceFree {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M - (M.trace / n) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- The four terms of `∂ₜπ - Rπ` combine to `-dΔρ + (Δρ) df + dρ - 2ρ dR`. -/
theorem momentum_balance {n : ℕ} (dρ dΔρ dR df dρt dft : Fin n → ℝ) (ρ R Δρ : ℝ)
    (hρt : dρt = dΔρ + (R - 1) • dρ + ρ • dR) (hft : dft = -dR + df) :
    (-dρt + (Δρ + (R - 1) * ρ) • df + ρ • dft) - R • (-dρ + ρ • df) =
      -dΔρ + Δρ • df + dρ - (2 * ρ) • dR := by
  subst hρt hft
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For `ρ = (1 - b)R + b`, `2(R dρ - ρ dR) = -2b dR`. -/
theorem mass_defect {n : ℕ} (b R : ℝ) (dR : Fin n → ℝ) :
    (2 : ℝ) • (R • ((1 - b) • dR) - ((1 - b) * R + b) • dR) = -(2 * b) • dR := by
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- In dimension two, `2 (x ⊙ y)° = x ⊗ y + y ⊗ x - ⟨x, y⟩ I`. -/
theorem traceFree_symProd (x y : Fin 2 → ℝ) :
    (2 : ℝ) • RicciFlow.Geometry.RicciFlowExamples.RelativeMomentum.traceFree
        (RicciFlow.Geometry.RicciFlowExamples.RelativeMomentum.symProd x y) =
      Matrix.vecMulVec x y + Matrix.vecMulVec y x -
        dotProduct x y • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceFree, symProd, vecMulVec, Matrix.trace, Fin.sum_univ_two, dotProduct] <;> ring

/-- If `dR = -(R + b/a) V` then `-b dR = ρ k V` with `ρ = aR + b`, `k = b/a`. -/
theorem flux_shift {n : ℕ} (a b R : ℝ) (ha : a ≠ 0) (V dR : Fin n → ℝ)
    (hdR : dR = -(R + b / a) • V) :
    -b • dR = ((a * R + b) * (b / a)) • V := by
  subst hdR
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- If `X = -df` and `dR = -(R + k) V` then `R df - dR = R (V - X) + k V`. -/
theorem shear_divergence {n : ℕ} (R k : ℝ) (V X df dR : Fin n → ℝ) (hX : X = -df)
    (hdR : dR = -(R + k) • V) :
    R • df - dR = R • (V - X) + k • V := by
  subst hX hdR
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- In dimension two, `2(∇²ρ - dρ ⊙ df)° = 2ρ (B + N)°` with `B = ∇² log ρ + (R/2) I`. -/
theorem stress_form (Hρ : Matrix (Fin 2) (Fin 2) ℝ) (dρ df : Fin 2 → ℝ) (ρ R : ℝ)
    (hρ : ρ ≠ 0) :
    (2 : ℝ) • RicciFlow.Geometry.RicciFlowExamples.RelativeMomentum.traceFree
        (Hρ - RicciFlow.Geometry.RicciFlowExamples.RelativeMomentum.symProd dρ df) =
      (2 * ρ) • RicciFlow.Geometry.RicciFlowExamples.RelativeMomentum.traceFree
        ((ρ⁻¹ • Hρ - (ρ ^ 2)⁻¹ • Matrix.vecMulVec dρ dρ +
            (R / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
          RicciFlow.Geometry.RicciFlowExamples.RelativeMomentum.symProd (-ρ⁻¹ • dρ)
            (-ρ⁻¹ • dρ + df)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceFree, symProd, vecMulVec, Matrix.trace, Fin.sum_univ_two] <;>
      field_simp <;> ring

/-- Entrywise, `∂ₛ (U_s ⊗ U_s) = -2 (V_s ⊙ U_s)/(R + s)` for `V_s = -w/(R + s)`. -/
theorem observer_shift_derivative {n : ℕ} (w X : Fin n → ℝ) (R s : ℝ) (hs : R + s ≠ 0)
    (i j : Fin n) :
    HasDerivAt (fun u : ℝ => (-(R + u)⁻¹ * w i - X i) * (-(R + u)⁻¹ * w j - X j))
      (-2 * ((1 / 2) * ((-(R + s)⁻¹ * w i) * (-(R + s)⁻¹ * w j - X j) +
          (-(R + s)⁻¹ * w i - X i) * (-(R + s)⁻¹ * w j))) / (R + s)) s := by
  have h1 : HasDerivAt (fun u : ℝ => R + u) 1 s := (hasDerivAt_id s).const_add R
  have h2 := h1.inv hs
  have hi := ((HasDerivAt.neg h2).mul_const (w i)).sub_const (X i)
  have hj := ((HasDerivAt.neg h2).mul_const (w j)).sub_const (X j)
  convert hi.mul hj using 1
  simp only [Pi.neg_apply, Pi.inv_apply]
  field_simp
  ring

/-- The page's test values (`U = V = 0`, `A = 0`, `B = -kI/2`) substituted by hand into its
unchecked equation for `DC`, plus `k'/2` with `k' = -k(1+k)`, give the reaction
`-(1 + 2k)(R + k)/2`; it is negative if `R + k > 0`, `k ≥ 0`. -/
theorem test_reaction {R k dk : ℝ} (hdk : dk = -k * (1 + k)) :
    (R + k) * (-k / 2) - (1 + k) * R / 2 + dk / 2 = -(1 + 2 * k) * (R + k) / 2 ∧
      (0 < R + k → 0 ≤ k → (R + k) * (-k / 2) - (1 + k) * R / 2 + dk / 2 < 0) := by
  subst hdk
  refine ⟨by ring, fun h hk => ?_⟩
  nlinarith

end RicciFlow.Geometry.RicciFlowExamples.RelativeMomentum

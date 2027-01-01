/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing the shift of the curvature density: the pointwise algebra

Source: DG Stacks, *Ricci flow on surfaces · An exponential error in the matrix estimate*
(`riemannian-geometry/ricci-flow/surfaces/correction.html`, sections *What if we change the
initial density?*, *What about the relative velocity?*, *The companion metric* and
*Check both signs at once*).

At one point and time of a Ricci flow on a surface, work in an orthonormal frame, so the metric
is the identity matrix. Let `R` be the scalar curvature, `w = ∇R` its gradient and `H = ∇²R` its
Hessian. For a shift `u` with `R + u ≠ 0` put

* `V_u = -∇ log (R + u) = -(R + u)⁻¹ w` (`velocity`),
* `B_u = ∇² log (R + u) + (R/2) g = (R + u)⁻¹ H - (R + u)⁻² w wᵀ + (R/2) I` (`harnack`).

The page compares two shifts `0 < s ≤ k` with `R + s > 0`, with `λ = (R + s)/(R + k)` and
`δ = (k - s)/(R + s)`. We check:

* `shift_derivative`: entrywise, `∂_u [(R + u)(B_u - (R/2) I)] = V_u V_uᵀ`;
* `shift_interpolation`: `B_k = λ B_s + (1 - λ)(R/2) I + δ V_k V_kᵀ`, and `velocity_ratio`:
  `V_k = λ V_s`;
* `harnack_lower`: a lower bound `B_s ≥ c I` gives
  `B_k ≥ (λ c + (1 - λ) R/2) I + δ V_k V_kᵀ` in the order of positive semidefinite matrices;
* `speed_gain`: for `0 < R + s ≤ R + k`, `|V_k|² ≤ λ |V_s|²`;
* `shift_flow`, `delta_at_zero`: the canonical shift `k = 1/(eᵗ - 1)` and the page's second shift
  `s = d₀ e⁻ᵗ / (1 + d₀(1 - e⁻ᵗ))` both solve `u' = -u(1 + u)`; `s < k`; and at `R = 0`,
  `δ = 1/(d₀(1 - e⁻ᵗ))`;
* `canonical_weight`, `late_integral`: with `η = e^{-t/2}`, `k = η²/(1 - η²)`; and
  `∫_T^∞ 4 eᵗ e^{-3t/2} dt = 8 e^{-T/2}`;
* `mixed_square`, `companion_absorb`: the two scalar square completions
  `2√(kδ)|U_e V_e| ≤ k|U|² + δ V_e²` and `C e⁻ᵗ x ≤ η x²/2 + C² e^{-2t}/(2η)`.

The scalar reaction bound (`late_reaction`) and the numerator identity (`shift_difference`) of the
same page are already checked in the site's `SurfaceObservers.lean`; they are not repeated.
Not proved here: the tensor evolution equations, the maximum principle for the matrix, the
geometric inputs (Hamilton's preliminary estimate, the lower curvature barrier), and the assembly
of the page's estimates `B_k ≥ (η|V|² - C e⁻ᵗ) g + δ V♭⊗V♭`,
`B_k ± 2√(kδ) V♭⊙U♭ ≥ (k|U|² - C e⁻ᵗ) g` and the companion estimate; only their algebraic steps
are checked.
-/

namespace RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation

open Matrix Real

/-- `V_u = -∇ log (R + u) = -(R + u)⁻¹ ∇R` in an orthonormal frame. -/
noncomputable def velocity {m : ℕ} (w : Fin m → ℝ) (R u : ℝ) : Fin m → ℝ :=
  -(R + u)⁻¹ • w

/-- `B_u = ∇² log (R + u) + (R/2) g` in an orthonormal frame, from the Hessian `H` and
gradient `w` of the scalar curvature `R`. -/
noncomputable def harnack {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) (R u : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (R + u)⁻¹ • H - ((R + u) ^ 2)⁻¹ • vecMulVec w w + (R / 2) • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Entrywise, `∂_u [(R + u)(B_u - (R/2) I)] = V_u V_uᵀ` wherever `R + u ≠ 0`. -/
theorem shift_derivative {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) (R u : ℝ)
    (hu : R + u ≠ 0) (i j : Fin m) :
    HasDerivAt (fun v : ℝ => (R + v) *
        (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.harnack H w R v i j -
          (R / 2) * (1 : Matrix (Fin m) (Fin m) ℝ) i j))
      (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R u i *
        RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R u j) u := by
  have hR : HasDerivAt (fun v : ℝ => R + v) 1 u := (hasDerivAt_id u).const_add R
  have hg : HasDerivAt (fun v : ℝ => H i j - w i * w j * (R + v)⁻¹)
      (-(w i * w j * (-(1 : ℝ) / (R + u) ^ 2))) u :=
    ((hR.inv hu).const_mul (w i * w j)).const_sub (H i j)
  have hev : ∀ᶠ v in nhds u, R + v ≠ 0 :=
    ((continuous_const.add continuous_id).continuousAt (x := u)).eventually_ne hu
  refine (hg.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hev] with v hv
    simp only [harnack, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul]
    field_simp
    ring
  · simp only [velocity, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- `B_k = λ B_s + (1 - λ)(R/2) I + δ V_k V_kᵀ` with `λ = (R+s)/(R+k)`, `δ = (k-s)/(R+s)`. -/
theorem shift_interpolation {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ)
    (R s k : ℝ) (hs : R + s ≠ 0) (hk : R + k ≠ 0) :
    RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.harnack H w R k =
      ((R + s) / (R + k)) •
          RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.harnack H w R s +
        ((1 - (R + s) / (R + k)) * (R / 2)) • (1 : Matrix (Fin m) (Fin m) ℝ) +
        ((k - s) / (R + s)) • Matrix.vecMulVec
          (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R k)
          (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R k) := by
  ext i j
  simp only [harnack, velocity, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, Matrix.one_apply, Pi.smul_apply]
  split_ifs <;> field_simp <;> ring

/-- The velocities of two shifts are proportional: `V_k = λ V_s`, `λ = (R+s)/(R+k)`. -/
theorem velocity_ratio {m : ℕ} (w : Fin m → ℝ) (R s k : ℝ) (hs : R + s ≠ 0) :
    RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R k =
      ((R + s) / (R + k)) •
        RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R s := by
  by_cases hk : R + k = 0
  · simp [velocity, hk]
  · ext i
    simp only [velocity, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- If `B_s ≥ c I` and `0 < R+s`, `s ≤ k`, then `B_k ≥ (λc + (1-λ)R/2) I + δ V_k V_kᵀ`. -/
theorem harnack_lower {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ)
    (R s k c : ℝ) (hs : 0 < R + s) (hsk : s ≤ k)
    (hB : (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.harnack H w R s -
      c • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) :
    (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.harnack H w R k -
      (((R + s) / (R + k)) * c + (1 - (R + s) / (R + k)) * (R / 2)) •
        (1 : Matrix (Fin m) (Fin m) ℝ) -
      ((k - s) / (R + s)) • Matrix.vecMulVec
        (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R k)
        (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R k)).PosSemidef := by
  have hk : 0 < R + k := by linarith
  have hl : 0 ≤ (R + s) / (R + k) := by positivity
  rw [shift_interpolation H w R s k hs.ne' hk.ne']
  convert hB.smul hl using 1
  module

/-- For `0 < R + s` and `s ≤ k`, `|V_k|² ≤ λ |V_s|²` with `λ = (R+s)/(R+k) ≤ 1`. -/
theorem speed_gain {m : ℕ} (w : Fin m → ℝ) (R s k : ℝ) (hs : 0 < R + s) (hsk : s ≤ k) :
    dotProduct (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R k)
        (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R k) ≤
      ((R + s) / (R + k)) *
        dotProduct
          (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R s)
          (RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation.velocity w R s) := by
  have hk : 0 < R + k := by linarith
  have hl0 : 0 ≤ (R + s) / (R + k) := by positivity
  have hl1 : (R + s) / (R + k) ≤ 1 := (div_le_one hk).2 (by linarith)
  have hx : 0 ≤ dotProduct (velocity w R s) (velocity w R s) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [velocity_ratio w R s k hs.ne', smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  nlinarith [mul_nonneg hl0 hx]

/-- `k = 1/(eᵗ-1)` and `s = d₀e⁻ᵗ/(1+d₀(1-e⁻ᵗ))` solve `u' = -u(1+u)`, and `0 < s < k`. -/
theorem shift_flow {d₀ t : ℝ} (hd : 0 < d₀) (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ => 1 / (Real.exp τ - 1))
        (-(1 / (Real.exp t - 1)) * (1 + 1 / (Real.exp t - 1))) t ∧
      HasDerivAt (fun τ : ℝ => d₀ * Real.exp (-τ) / (1 + d₀ * (1 - Real.exp (-τ))))
        (-(d₀ * Real.exp (-t) / (1 + d₀ * (1 - Real.exp (-t)))) *
          (1 + d₀ * Real.exp (-t) / (1 + d₀ * (1 - Real.exp (-t))))) t ∧
      0 < d₀ * Real.exp (-t) / (1 + d₀ * (1 - Real.exp (-t))) ∧
      d₀ * Real.exp (-t) / (1 + d₀ * (1 - Real.exp (-t))) < 1 / (Real.exp t - 1) := by
  have he : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
  have hx0 : 0 < Real.exp (-t) := Real.exp_pos _
  have hx1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hxe : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hD : 0 < 1 + d₀ * (1 - Real.exp (-t)) := by nlinarith
  have he1 : Real.exp t - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, by positivity, ?_⟩
  · have h := (hasDerivAt_const t (1 : ℝ)).div ((Real.hasDerivAt_exp t).sub_const 1) he1
    convert h using 1
    field_simp
    ring
  · have hN : HasDerivAt (fun τ : ℝ => d₀ * Real.exp (-τ)) (d₀ * (Real.exp (-t) * -1)) t :=
      ((hasDerivAt_neg t).exp).const_mul d₀
    have hDd : HasDerivAt (fun τ : ℝ => 1 + d₀ * (1 - Real.exp (-τ)))
        (d₀ * -(Real.exp (-t) * -1)) t :=
      ((((hasDerivAt_neg t).exp).const_sub 1).const_mul d₀).const_add 1
    convert hN.div hDd hD.ne' using 1
    field_simp
    ring
  · rw [div_lt_div_iff₀ hD (by linarith)]
    have : d₀ * Real.exp (-t) * (Real.exp t - 1) = d₀ - d₀ * Real.exp (-t) := by
      linear_combination d₀ * hxe
    rw [this]
    nlinarith

/-- At `R = 0` the excess `δ = (k - s)/s` of the two shifts equals `1/(d₀(1 - e⁻ᵗ))`. -/
theorem delta_at_zero {d₀ t : ℝ} (hd : 0 < d₀) (ht : 0 < t) :
    (1 / (Real.exp t - 1) - d₀ * Real.exp (-t) / (1 + d₀ * (1 - Real.exp (-t)))) /
        (0 + d₀ * Real.exp (-t) / (1 + d₀ * (1 - Real.exp (-t)))) =
      1 / (d₀ * (1 - Real.exp (-t))) := by
  have hx0 : 0 < Real.exp (-t) := Real.exp_pos _
  have hx1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have he : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
  have hxe : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hD : 0 < 1 + d₀ * (1 - Real.exp (-t)) := by nlinarith
  have hk : 1 / (Real.exp t - 1) = Real.exp (-t) / (1 - Real.exp (-t)) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    linear_combination (-1 : ℝ) * hxe
  have h1x : 1 - Real.exp (-t) ≠ 0 := by linarith
  have hx0' : Real.exp (-t) ≠ 0 := hx0.ne'
  have hd0 : d₀ ≠ 0 := hd.ne'
  have hD' : 1 + d₀ * (1 - Real.exp (-t)) ≠ 0 := hD.ne'
  rw [hk, zero_add]
  generalize Real.exp (-t) = x at *
  have hD'' : 1 + (1 - x) * d₀ ≠ 0 := by rw [mul_comm]; exact hD'
  field_simp
  ring

/-- With `η = e^{-t/2}`, the canonical shift is `k = 1/(eᵗ - 1) = η²/(1 - η²)`. -/
theorem canonical_weight {t : ℝ} (ht : 0 < t) :
    1 / (Real.exp t - 1) = Real.exp (-t / 2) ^ 2 / (1 - Real.exp (-t / 2) ^ 2) := by
  have h2 : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have he : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
  have he0 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have he1 : Real.exp t - 1 ≠ 0 := by linarith
  rw [h2, Real.exp_neg]
  field_simp

/-- `∫_T^∞ 4 eᵗ e^{-3t/2} dt = 8 e^{-T/2}`. -/
theorem late_integral (T : ℝ) :
    ∫ t in Set.Ioi T, 4 * Real.exp t * Real.exp (-(3 * t / 2)) = 8 * Real.exp (-(T / 2)) := by
  have h : ∀ t : ℝ, 4 * Real.exp t * Real.exp (-(3 * t / 2)) = 4 * Real.exp (-(1 / 2) * t) := by
    intro t
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
  ring_nf

/-- Square completion: if `a² ≤ U2` then `2√(kδ)|ab| ≤ k U2 + δ b²`. -/
theorem mixed_square {k δ U2 a b : ℝ} (hk : 0 ≤ k) (hδ : 0 ≤ δ) (ha : a ^ 2 ≤ U2) :
    2 * Real.sqrt (k * δ) * |a * b| ≤ k * U2 + δ * b ^ 2 := by
  have h1 : (Real.sqrt k * |a|) ^ 2 = k * a ^ 2 := by rw [mul_pow, Real.sq_sqrt hk, sq_abs]
  have h2 : (Real.sqrt δ * |b|) ^ 2 = δ * b ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ, sq_abs]
  rw [Real.sqrt_mul hk, abs_mul]
  nlinarith [sq_nonneg (Real.sqrt k * |a| - Real.sqrt δ * |b|), mul_le_mul_of_nonneg_left ha hk]

/-- Square completion: `C e⁻ᵗ x ≤ η x²/2 + C² e^{-2t}/(2η)` for `η > 0`. -/
theorem companion_absorb {C η t x : ℝ} (hη : 0 < η) :
    C * Real.exp (-t) * x ≤ η * x ^ 2 / 2 + C ^ 2 * Real.exp (-(2 * t)) / (2 * η) := by
  have h2 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have key : 0 ≤ (η * x - C * Real.exp (-t)) ^ 2 / (2 * η) := by positivity
  have hid : η * x ^ 2 / 2 + C ^ 2 * Real.exp (-t) ^ 2 / (2 * η) - C * Real.exp (-t) * x =
      (η * x - C * Real.exp (-t)) ^ 2 / (2 * η) := by
    field_simp
    ring
  rw [h2]
  linarith

end RicciFlow.Geometry.RicciFlowExamples.ShiftInterpolation

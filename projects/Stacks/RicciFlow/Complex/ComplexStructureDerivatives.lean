/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.LinearComplexStructure
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic

/-! # Inversion keeps the quarter turn, conjugation reverses it

Regard `ℂ` as the real plane `ℝ²`, and let `J₀ : ℂ → ℂ`, `J₀ h = i h`, be multiplication by `i`
(`quarterTurn`). It is real-linear and turns every vector counterclockwise through a right angle,
and `J₀ (J₀ h) = -h` (`quarterTurn_quarterTurn`). So it is a complex structure on `ℝ²` in the
sense of `RicciFlow.Complex.LinearComplexStructure`.

For a map `F : ℂ → ℂ` and a point `z`, write `dF_z = fderiv ℝ F z : ℂ →L[ℝ] ℂ` for the *real*
derivative: the real-linear map with `F (z + v) = F z + dF_z v + o(|v|)`.

* **Holomorphic maps commute with the quarter turn.** If `F` is complex-differentiable at `z`,
  then `dF_z` is multiplication by the complex number `F'(z)`, so
  `dF_z (i v) = i dF_z v`, that is `dF_z ∘ J₀ = J₀ ∘ dF_z`
  (`fderiv_comm_quarterTurn_of_differentiableAt`).
* **Inversion.** For `F z = 1/z` and `z ≠ 0`, `dF_z v = -v/z²`, and `dF_z ∘ J₀ = J₀ ∘ dF_z`
  (`fderiv_inv_comm_quarterTurn`). By `complexLinearOfCommute` of
  `RicciFlow.Complex.LinearComplexStructure`, `dF_z` is then complex-linear.
* **Conjugation.** For `F z = z̄`, `dF_z v = v̄` at every point, and
  `dF_z (i v) = \overline{i v} = -i v̄`, that is `dF_z ∘ J₀ = -(J₀ ∘ dF_z)`
  (`fderiv_conj_anticomm_quarterTurn`). Conjugation is a smooth real change of coordinates that
  reverses the quarter turn, so it is not complex-linear.

Source: The Geometry and Topology Stacks Project, Complex Geometry, *What is a complex structure?*
(`threetheorems/complex-geometry/foundations/complex-structure.html#inversion-commutes`, with the
exercise on conjugation there). The Lean statements and proofs here are the project team's
adaptation of that passage.
-/

namespace RicciFlow.Complex.ComplexStructureDerivatives

/-- The quarter turn `J₀` of the real plane `ℂ ≅ ℝ²`: multiplication by `i`, viewed as a
continuous real-linear map `ℂ →L[ℝ] ℂ`. It sends `1` to `i` and `i` to `-1`. -/
noncomputable def quarterTurn : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ Complex.I

/-- `J₀ h = i h`. -/
theorem quarterTurn_apply (h : ℂ) : quarterTurn h = Complex.I * h :=
  rfl

/-- `J₀` squares to `-id`, because `i² = -1`. This is the hypothesis `hJ` of
`RicciFlow.Complex.LinearComplexStructure` for `V = ℂ` and `J = J₀`. -/
theorem quarterTurn_quarterTurn (h : ℂ) : quarterTurn (quarterTurn h) = -h := by
  simp only [quarterTurn_apply, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- If `f` is complex-differentiable at `z`, its real derivative is its complex derivative with
the scalars restricted to `ℝ`: the same map, now regarded only as real-linear. -/
theorem fderiv_real_eq_restrictScalars {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
  (hf.hasFDerivAt.restrictScalars ℝ).fderiv

/-- **A holomorphic map commutes with the quarter turn.** If `f : ℂ → ℂ` is
complex-differentiable at `z` (hypothesis `hf`), then its real derivative `df_z` satisfies
`df_z ∘ J₀ = J₀ ∘ df_z`, that is `df_z (i h) = i df_z h`. The hypothesis is used to identify
`df_z` with the complex derivative (`fderiv_real_eq_restrictScalars`), which is complex-linear and
so commutes with multiplication by `i`. -/
theorem fderiv_comm_quarterTurn_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    (fderiv ℝ f z).comp quarterTurn = quarterTurn.comp (fderiv ℝ f z) := by
  ext1 h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, quarterTurn_apply,
    quarterTurn_apply, fderiv_real_eq_restrictScalars hf,
    ContinuousLinearMap.coe_restrictScalars', ← smul_eq_mul, map_smul, smul_eq_mul]

/-- **Inversion carries a quarter turn to a quarter turn.** Let `F z = 1/z` and `z ≠ 0`. The real
derivative of `F` at `z` is `dF_z h = -h/z²`, and it commutes with `J₀`:
`dF_z (i h) = -i h/z² = i dF_z h`. The hypothesis `z ≠ 0` gives the complex derivative
`-1/z²` (`hasDerivAt_inv`); the commutation is the holomorphic case
`fderiv_comm_quarterTurn_of_differentiableAt`. -/
theorem fderiv_inv_comm_quarterTurn {z : ℂ} (hz : z ≠ 0) :
    (∀ h : ℂ, fderiv ℝ (fun w : ℂ => w⁻¹) z h = -(h / z ^ 2)) ∧
      (fderiv ℝ (fun w : ℂ => w⁻¹) z).comp quarterTurn =
        quarterTurn.comp (fderiv ℝ (fun w : ℂ => w⁻¹) z) := by
  have hd := hasDerivAt_inv hz
  refine ⟨fun h => ?_, fderiv_comm_quarterTurn_of_differentiableAt hd.differentiableAt⟩
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [div_eq_mul_inv]

/-- **Conjugation reverses the quarter turn.** Let `F z = z̄`. Conjugation is real-linear, so its
real derivative at every point `z` is conjugation itself, `dF_z h = h̄`, and
`dF_z (i h) = \overline{i h} = -i h̄`, that is `dF_z ∘ J₀ = -(J₀ ∘ dF_z)`. No hypothesis on `z`
is needed. -/
theorem fderiv_conj_anticomm_quarterTurn (z : ℂ) :
    (∀ h : ℂ, fderiv ℝ (fun w : ℂ => (starRingEnd ℂ) w) z h = (starRingEnd ℂ) h) ∧
      (fderiv ℝ (fun w : ℂ => (starRingEnd ℂ) w) z).comp quarterTurn =
        -(quarterTurn.comp (fderiv ℝ (fun w : ℂ => (starRingEnd ℂ) w) z)) := by
  have hd : fderiv ℝ (fun w : ℂ => (starRingEnd ℂ) w) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).fderiv
  refine ⟨fun h => by rw [hd]; rfl, ?_⟩
  rw [hd]
  ext1 h
  simp [quarterTurn_apply]

end RicciFlow.Complex.ComplexStructureDerivatives

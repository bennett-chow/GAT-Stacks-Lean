module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace GenericTypeI.Errata.Sec10To11AppDRefuterAudit

open Real

/-!
# Refuter audit: Sections 10--11 and Appendix D

This file records the parts of the audit of
`paper/generic-type-i.tex` lines 9064--13059 and the main-chain inputs of
Appendix D that can be checked by elementary algebra:

* the area clock of `prop:regular-pole-dissipation` (lines 10576--10587):
  the sharp Gauss--Bonnet constant is `-4π`, while the manuscript uses the
  weaker but still valid `-2π`; the elapsed backward time `v w` is exactly
  what makes the weaker bound sufficient;
* the explicit barrier exponent of `prop:weighted-fast-curvature`
  (lines 11294--11328 and 11413--11416): `d₀ = min{1/5, 1/1152} = 1/1152`
  and `β = d₀/8 = 1/9216`;
* the two-by-two trace block of the model endomorphism
  (lines 10960--11010), whose eigenvalues are `-1/2` and `+1/2`;
* the product-entropy radius algebra of `sec:product-entropy-radius`
  (lines 28035--28120), including `E = l/(2√2)`;
* the elementary radius mismatch in the optional pointwise-barrier
  comparison at lines 11294--11316, where `r = (1/2)c_*√s` is compared
  with a central estimate stated at time `s₀ = s - L`.

No statement below uses a placeholder proof or a linter override.  The file
is a candidate audit; the manuscript statements themselves are not weakened
or changed here.
-/

/-- Conditional algebra for the area clock at `paper:10576--10582`.

Assume the integrated Gauss identity `IR = 2 IK + 2 IRic + III` and
Gauss--Bonnet `IK = 2π`; then
`-(1/2)(IR + 2 IK + III) = -4π - (IRic + III)`.
This lemma proves only this arithmetic.  It does **not** prove the Gauss
equation, Gauss--Bonnet, or the existence of the area minimizer; those are
geometric inputs checked in `the project notes`. -/
lemma projective_area_sharp_constant
    (IR IK IRic III : ℝ) (hK : IK = 2 * Real.pi)
    (hGauss : IR = 2 * IK + 2 * IRic + III) :
    -(1 / 2) * (IR + 2 * IK + III) = -4 * Real.pi - (IRic + III) := by
  rw [hK] at hGauss ⊢
  linarith

/-- The manuscript's weaker inequality `D⁺A ≤ -2π + C A` follows from the
sharp conditional one `D⁺A ≤ -4π + C A` (no sign hypothesis on `C A` is
needed for this arithmetic).  Thus the local area clock is not a false step;
it uses a non-sharp constant. -/
lemma area_derivative_weaker_bound
    (Dsharp : ℝ) (C A : ℝ)
    (hsharp : Dsharp ≤ -4 * Real.pi + C * A) :
    Dsharp ≤ -2 * Real.pi + C * A := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  linarith

/-- If the area of the central projective plane at backward time `v w` is
`4π v w` and the area decreases at the linear rate `2π`, the whole remaining
lifespan is `2 v w`.  The plane already sits `v w` before the pole time, so
the bound leaves `v w` for `T - t`; this is exactly the estimate
`limsup (T_i - t_i)/w_i ≤ v` at `paper:10585--10587`. -/
lemma area_clock_two_pi_lifespan
    (v w : ℝ) (_hv : 0 < v) (_hw : 0 < w) :
    (4 * Real.pi * v * w) / (2 * Real.pi) = 2 * v * w := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

/-- The sharp `-4π` clock would give lifespan `v w` from the same slice. -/
lemma area_clock_four_pi_lifespan
    (v w : ℝ) (_hv : 0 < v) (_hw : 0 < w) :
    (4 * Real.pi * v * w) / (4 * Real.pi) = v * w := by
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- The sharp clock would leave no positive time for `T - t`; the manuscript's
`-2π` clock is precisely what leaves the factor `v w`.  This is the arithmetic
content of the suspect `-2π` versus `-4π` at `paper:10576--10587`: the weaker
constant is sufficient, and the sharper one would need the correction term
`+C A` to recover the elapsed time. -/
lemma area_clock_weaker_leaves_vw
    (v w : ℝ) (_hv : 0 < v) (_hw : 0 < w) :
    2 * v * w - v * w = v * w := by
  ring

/-- A nonnegative quantity bounded above by every positive `v` is zero.  This
is the final `v ↓ 0` step in the area-clock argument. -/
lemma eq_zero_of_forall_pos_le
    (x : ℝ) (hx : 0 ≤ x) (h : ∀ v : ℝ, 0 < v → x ≤ v) : x = 0 := by
  by_contra hx0
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hhalf : x ≤ x / 2 := h (x / 2) (by positivity)
  linarith

/-- The explicit constants at `paper:11413`: the barrier exponent is
`d₀ = min{2ν, (1-η)² c_*²/(16κ)}`.  With `ν = 1/10`, `η = 5/6`,
`c_* = 1`, `κ = 2`, this is `min{1/5, 1/1152} = 1/1152`. -/
lemma fast_curvature_d0_value :
    min (1 / 5 : ℝ) (1 / 1152) = 1 / 1152 := by
  rw [min_eq_right]
  norm_num

/-- With `β = d₀/8`, the value at `paper:11413` is `1/9216`. -/
lemma fast_curvature_beta_value :
    (1 / 1152 : ℝ) / 8 = 1 / 9216 := by
  norm_num

/-- `β = 1/9216` is strictly positive. -/
lemma fast_curvature_beta_pos : (0 : ℝ) < 1 / 9216 := by
  norm_num

/-- The optional pointwise-barrier comparison at `paper:11294--11316` uses
`r = (1/2)c_*√s` while the displayed central estimate
`eq:fast-central-curvature` is stated at time `s₀ = s - L` on the smaller
radius `(1/2)c_*√s₀`.  For `L > 0` the barrier radius is strictly larger.
The main translated-Gaussian argument supplies a stronger rate, so this is a
presentation gap in the comparison, not a failure of the proposition. -/
lemma barrier_radius_exceeds_stated_central
    (c s L : ℝ) (hc : 0 < c) (hL : 0 < L) (hs : L < s) :
    (c / 2 * Real.sqrt (s - L)) ^ 2 < (c / 2 * Real.sqrt s) ^ 2 := by
  have hs0 : 0 < s - L := by linarith
  have hsqrt : Real.sqrt (s - L) < Real.sqrt s :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hcpos : 0 < c / 2 := by positivity
  have hlt : c / 2 * Real.sqrt (s - L) < c / 2 * Real.sqrt s :=
    mul_lt_mul_of_pos_left hsqrt hcpos
  have hnonneg : 0 ≤ c / 2 * Real.sqrt (s - L) := by positivity
  nlinarith

/-- The trace block of the model endomorphism at
`paper:10903--10908`, written in the coordinates `(u,y)` used before the
change to `y-u/2`:

```
(u', y') = ( -u/2,  -u/2 + y/2 ).
```

The manuscript's table is diagonal in `(u, z)` with `z = y-u/2`, entries
`-1/2` and `+1/2`; `traceBlockMatrix_z_action` below proves exactly that
change.  This replaces an earlier audit block which used an incorrect
`1/4` entry. -/
def traceBlockMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 / 2 : ℝ), 0], ![-1 / 2, 1 / 2]]

lemma traceBlockMatrix_det : traceBlockMatrix.det = -(1 / 4 : ℝ) := by
  simp [traceBlockMatrix, Matrix.det_fin_two]
  norm_num

lemma traceBlockMatrix_trace : traceBlockMatrix.trace = 0 := by
  simp [traceBlockMatrix, Matrix.trace_fin_two]
  norm_num

/-- The action of the block on a vector `(u,y)`. -/
lemma traceBlockMatrix_apply (u y : ℝ) :
    traceBlockMatrix.mulVec ![u, y] =
      ![-(1 / 2) * u, -(1 / 2) * u + (1 / 2) * y] := by
  ext i
  fin_cases i <;> simp [traceBlockMatrix, Matrix.mulVec] <;> norm_num

/-- The first component is `-u/2`. -/
lemma traceBlockMatrix_u (u y : ℝ) :
    (traceBlockMatrix.mulVec ![u, y]) 0 = -(1 / 2) * u := by
  rw [traceBlockMatrix_apply]
  norm_num

/-- In the coordinate `z = y-u/2` the second component is `+z/2`; this is
the manuscript's diagonal table entry `+1/2` for `y-u/2`. -/
lemma traceBlockMatrix_z_action (u y : ℝ) :
    (traceBlockMatrix.mulVec ![u, y]) 1 -
        (traceBlockMatrix.mulVec ![u, y]) 0 / 2 =
      (1 / 2) * (y - u / 2) := by
  rw [traceBlockMatrix_apply]
  norm_num
  ring

/-- The table at `paper:10903--10908` in one statement: `u` transforms by
`-1/2` and `y-u/2` transforms by `+1/2`. -/
lemma traceBlockMatrix_table (u y : ℝ) :
    (traceBlockMatrix.mulVec ![u, y]) 0 = -(1 / 2) * u ∧
      (traceBlockMatrix.mulVec ![u, y]) 1 -
          (traceBlockMatrix.mulVec ![u, y]) 0 / 2 =
        (1 / 2) * (y - u / 2) := by
  exact ⟨traceBlockMatrix_u u y, traceBlockMatrix_z_action u y⟩

/-- The matrix has eigenvalue `-1/2`: its determinant after subtracting
`(-1/2)I` vanishes. -/
lemma traceBlockMatrix_eigen_neg_half :
    (traceBlockMatrix - (-1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  simp [traceBlockMatrix, Matrix.det_fin_two]

/-- The matrix has eigenvalue `+1/2`. -/
lemma traceBlockMatrix_eigen_pos_half :
    (traceBlockMatrix - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  simp [traceBlockMatrix, Matrix.det_fin_two]

/-- The product-entropy radius algebra at `paper:28100--28115`: if
`E² = l²/8`, then `E = l/(2√2)` for `l ≥ 0`. -/
lemma product_entropy_radius_sq (l : ℝ) (_hl : 0 ≤ l) :
    (l / (2 * Real.sqrt 2)) ^ 2 = l ^ 2 / 8 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsqrt]
  rw [Real.sq_sqrt h2]
  ring

/-- The difference of the two entropy scales in `sec:product-entropy-radius`
has exponent `1/16 - 1/32 = 1/32`; this is the arithmetic behind the
`l²/32` in `paper:28085`. -/
lemma product_entropy_log_coefficient :
    (1 / 16 : ℝ) - 1 / 32 = 1 / 32 := by
  norm_num

/-- The final `E` formula is consistent with the `l²/32` logarithm: replacing
`l` by `l/√2` in `exp(-l²/16)` gives `exp(-l²/32)`. -/
lemma product_entropy_second_scale_exponent (l : ℝ) :
    (l / Real.sqrt 2) ^ 2 / 16 = l ^ 2 / 32 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsqrt]
  rw [Real.sq_sqrt h2]
  ring

end GenericTypeI.Errata.Sec10To11AppDRefuterAudit

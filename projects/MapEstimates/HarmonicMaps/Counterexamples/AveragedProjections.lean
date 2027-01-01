/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Averages of projections need not have a manifold of fixed points

For every positive tolerance, two orthogonal rank-one projections in the
Euclidean plane have an average arbitrarily close to a rank-one projection,
with an arbitrarily small idempotency defect, whose only fixed point is zero.
All operators are continuous linear maps, so their second derivatives vanish.

This refutes the approximate-projection inference used in Chow--Jiang--Naber,
`Chapter6.tex`, `p:reifenberg:local_graph`, snapshot `received-2026-10-23`.
It does not refute the intended Reifenberg existence theorem or assert that
the example realizes every global stopping-scale and partition hypothesis.
-/

open InnerProductSpace
noncomputable section
namespace Counterexample
local notation "E" => EuclideanSpace ℝ (Fin 2)

private def tiltedUnit (δ : ℝ) (sign : ℝ) : E :=
  WithLp.toLp 2 ![Real.sqrt (1 - δ), sign * Real.sqrt δ]

private theorem tiltedUnit_norm {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {sign : ℝ} (hs : sign ^ 2 = 1) : ‖tiltedUnit δ sign‖ = 1 := by
  have he : ‖tiltedUnit δ sign‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [tiltedUnit, Fin.sum_univ_two, Real.norm_eq_abs, mul_pow, hs,
      Real.sq_sqrt hδ, Real.sq_sqrt (sub_nonneg.mpr hδ₁)]
  nlinarith [norm_nonneg (tiltedUnit δ sign)]

private def lineProjection (δ sign : ℝ) : E →L[ℝ] E :=
  rankOne ℝ (tiltedUnit δ sign) (tiltedUnit δ sign)

private def averageProjection (δ : ℝ) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (lineProjection δ 1 + lineProjection δ (-1))

private theorem averageProjection_apply {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (x : E) :
    averageProjection δ x = WithLp.toLp 2 ![(1 - δ) * x 0, δ * x 1] := by
  ext i
  fin_cases i <;>
    simp [averageProjection, lineProjection, tiltedUnit, rankOne_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  all_goals
    ring_nf
    simp [Real.sq_sqrt hδ, Real.sq_sqrt (sub_nonneg.mpr hδ₁)]
    ring

private theorem averageProjection_fixed_iff {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (x : E) :
    averageProjection δ x = x ↔ x = 0 := by
  constructor
  · intro hx
    rw [averageProjection_apply hδ.le hδ₁.le] at hx
    have h0 := congrArg (fun z : E => z 0) hx
    have h1 := congrArg (fun z : E => z 1) hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hx0 : x 0 = 0 := by
      have hh : δ * x 0 = 0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_left hδ.ne'
    have hx1 : x 1 = 0 := by
      have hh : (δ - 1) * x 1 = 0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hδ₁.ne)
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    exact map_zero _


private def coordinateProjection (i : Fin 2) : E →L[ℝ] E :=
  rankOne ℝ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

private theorem averageProjection_sub_horizontal {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    averageProjection δ - coordinateProjection 0 =
      δ • (coordinateProjection 1 - coordinateProjection 0) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [sub_apply, averageProjection_apply hδ hδ₁]
  ext i
  fin_cases i <;>
    simp [coordinateProjection, rankOne_apply, EuclideanSpace.inner_single_left,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private theorem averageProjection_norm_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ‖averageProjection δ - coordinateProjection 0‖ ≤ 2 * δ := by
  rw [averageProjection_sub_horizontal hδ hδ₁, norm_smul, Real.norm_of_nonneg hδ]
  have hp (i : Fin 2) : ‖coordinateProjection i‖ = 1 := by
    simp [coordinateProjection]
  calc
    δ * ‖coordinateProjection 1 - coordinateProjection 0‖ ≤
        δ * (‖coordinateProjection 1‖ + ‖coordinateProjection 0‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hδ
    _ = 2 * δ := by rw [hp, hp]; ring

private theorem averageProjection_defect {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    averageProjection δ * averageProjection δ - averageProjection δ =
      (δ * (δ - 1)) • ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [sub_apply, mul_apply_eq_comp,
    averageProjection_apply hδ hδ₁, smul_apply, ContinuousLinearMap.id_apply]
  ext i
  fin_cases i <;> simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem averageProjection_defect_norm_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ‖averageProjection δ * averageProjection δ - averageProjection δ‖ ≤ δ := by
  rw [averageProjection_defect hδ hδ₁, norm_smul, Real.norm_eq_abs,
    ContinuousLinearMap.norm_id, mul_one, abs_mul, abs_of_nonneg hδ,
    abs_of_nonpos (sub_nonpos.mpr hδ₁)]
  nlinarith [sq_nonneg δ]

/-- Even averaging genuine orthogonal line projections does not rescue the fixed-set inference. -/
theorem exists_average_projections_near_projection_fixed_iff_zero
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ P Q : E →L[ℝ] E,
      IsStarProjection P₀ ∧ P₀.rank = 1 ∧
      IsStarProjection P ∧ P.rank = 1 ∧
      IsStarProjection Q ∧ Q.rank = 1 ∧
      ‖(1 / 2 : ℝ) • (P + Q) - P₀‖ < ε ∧
      ‖((1 / 2 : ℝ) • (P + Q)) * ((1 / 2 : ℝ) • (P + Q)) -
        (1 / 2 : ℝ) • (P + Q)‖ < ε ∧
      ∀ x : E, ((1 / 2 : ℝ) • (P + Q)) x = x ↔ x = 0 := by
  let δ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hnorm (s : ℝ) (hs : s ^ 2 = 1) : ‖tiltedUnit δ s‖ = 1 :=
    tiltedUnit_norm hδ.le hδ₁.le hs
  have hne (s : ℝ) (hs : s ^ 2 = 1) : tiltedUnit δ s ≠ 0 := by
    intro hz
    simpa only [hz, norm_zero, zero_ne_one] using hnorm s hs
  refine ⟨coordinateProjection 0, lineProjection δ 1, lineProjection δ (-1),
    isStarProjection_rankOne_self (by simp), ?_,
    isStarProjection_rankOne_self (hnorm 1 (by norm_num)), ?_,
    isStarProjection_rankOne_self (hnorm (-1) (by norm_num)), ?_, ?_, ?_, ?_⟩
  · exact rank_rankOne (by simp : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E) ≠ 0)
      (by simp)
  · exact rank_rankOne (hne 1 (by norm_num)) (hne 1 (by norm_num))
  · exact rank_rankOne (hne (-1) (by norm_num)) (hne (-1) (by norm_num))
  · exact lt_of_le_of_lt (averageProjection_norm_sub_le hδ.le hδ₁.le) (by linarith)
  · exact lt_of_le_of_lt (averageProjection_defect_norm_le hδ.le hδ₁.le) (by linarith)
  · exact averageProjection_fixed_iff hδ hδ₁

end Counterexample

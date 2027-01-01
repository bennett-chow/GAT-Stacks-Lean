/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CylinderScalarMargin
import RicciFlow.VolumeDichotomy.SimpleTopLine

/-! # The lower trace ratio detects the cylindrical neighborhood on the scalar switching band -/
noncomputable section
open Filter Set Matrix
open scoped Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

/-- The ordered frame with the top eigenvalue in slot zero represents a normalized cylinder. -/
theorem rankOneDiagonal_half_mem_normalizedCylinderSectionalMatrices :
    rankOneDiagonal (1 / 2) ∈ normalizedCylinderSectionalMatrices := by
  let e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  refine ⟨e,mem_sphere_zero_iff_norm.mpr (by simp [e]),?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [e,normalizedCylinderSectionalMatrix,rankOneDiagonal,Matrix.vecMulVec_apply,
      Matrix.diagonal_apply,PiLp.single_apply]

/-- On the bounded scalar band, small trace and cone errors and small b/w put the actual
scalar-normalized diagonal into any prescribed open cylindrical neighborhood. -/
theorem exists_ratio_threshold_for_cylinder_neighborhood
    {U : Set (Matrix (Fin 3) (Fin 3) ℝ)} (hU : IsOpen U)
    (haxis : rankOneDiagonal (1 / 2) ∈ U) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ S : ℝ, 2 ≤ S →
      ∀ μ : Fin 3 → ℝ, μ 1 ≤ μ 2 → 0 < μ 0 → μ 0 ≤ 5 →
      |S/2 - (μ 0 + (μ 1 + μ 2))| ≤ η → -η ≤ μ 1 →
      (μ 1 + μ 2) / μ 0 ≤ η → S⁻¹ • Matrix.diagonal μ ∈ U := by
  let axis : Fin 3 → ℝ := ![1/2,0,0]
  have hc : Continuous (Matrix.diagonal : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :=
    continuous_id.matrix_diagonal
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    ((hU.preimage hc).mem_nhds (show axis ∈ Matrix.diagonal ⁻¹' U from haxis))
  let η := min 1 (r/8)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hηr : η ≤ r/8 := min_le_right _ _
  refine ⟨η,hη,min_le_left _ _,?_⟩
  intro S hS μ hord hw hw5 htrace hu hratio
  have hSpos : 0 < S := by linarith
  have hb := (div_le_iff₀ hw).mp hratio
  have hηw := mul_le_mul_of_nonneg_left hw5 hη.le
  have hbig := mul_le_mul_of_nonneg_left hS hr.le
  have h0 : |μ 0 / S - 1/2| < r := by
    apply abs_lt.mpr
    constructor
    · have h : (1/2-r)*S < μ 0 := by
        nlinarith only [(abs_le.mp htrace).2,hb,hηw,hηr,hbig,hr]
      linarith only [(lt_div_iff₀ hSpos).mpr h]
    · have h : μ 0 < (1/2+r)*S := by
        nlinarith only [(abs_le.mp htrace).1,hu,hord,hηr,hbig,hr]
      linarith only [(div_lt_iff₀ hSpos).mpr h]
  have hu' : |μ 1 / S| < r := by
    apply abs_lt.mpr
    constructor
    · apply (lt_div_iff₀ hSpos).mpr
      nlinarith only [hu,hηr,hbig,hr]
    · apply (div_lt_iff₀ hSpos).mpr
      nlinarith only [hb,hηw,hord,hηr,hbig,hr]
  have hz' : |μ 2 / S| < r := by
    apply abs_lt.mpr
    constructor
    · apply (lt_div_iff₀ hSpos).mpr
      nlinarith only [hu,hord,hηr,hbig,hr]
    · apply (div_lt_iff₀ hSpos).mpr
      nlinarith only [hb,hηw,hu,hηr,hbig,hr]
  let v := fun i => μ i / S
  have hv : v ∈ Metric.ball axis r := by
    rw [Metric.mem_ball,dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · rw [Real.dist_eq]
      exact h0
    · rw [Real.dist_eq]
      change |μ 1 / S - 0| < r
      rwa [sub_zero]
    · rw [Real.dist_eq]
      change |μ 2 / S - 0| < r
      rwa [sub_zero]
  have hmat : S⁻¹ • Matrix.diagonal μ = Matrix.diagonal v := by
    ext i j
    by_cases h : i = j
    · subst j; simp [v,Matrix.smul_apply,div_eq_inv_mul]
    · simp [v,Matrix.smul_apply,h]
  rw [hmat]
  exact hball hv

end RicciFlow.VolumeDichotomy
